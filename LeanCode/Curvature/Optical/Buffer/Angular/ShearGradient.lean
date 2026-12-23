import Curvature.Optical.Buffer.Angular.Fields
import Curvature.Optical.Buffer.Angular.OrdinaryNormal
import Curvature.Optical.Buffer.Angular.SpatialRule
import Curvature.Optical.Buffer.Frame

/-!
# The gradient of the shear in the prepared frame

For `st:fd115-1:shear-derivatives`. The entries `χ(E_i,E_j)` in the angle independent frame satisfy
`|X(χ(E_i,E_j))| ≤ |D_X^Pχ| + 2|χ|(|𝒜|+|∇N|)` for every unit vector X tangent to the slice, since a
screen tensor sees only `ΠE_i` and the normal coefficient of `ΠE_i` is not differentiated. In an
adapted frame this bounds the array of the gradients by `∇̸χ`, `D_L^Pχ`, `D_B^Pχ` and products.
-/

open Finset IsManifold Module Set
open scoped ContDiff Manifold
noncomputable section

namespace Curvature.Optical.Buffer

open Angular (Space Sphere)
open AngularGeometry AngularGeometry.NormalSlab AngularGeometry.PositivePhase
open FixedFace (turnObserver)
open Function (update)
open MassiveShear (screen_tensor chi_screen DP_pull)
open PhaseSlab (covE vsize)
open Slab (side)

variable {J : Time.Domain} {D : NormalSlab J Space Space} {P : SpherePhase D} {θ : Sphere}
    {p : ℝ × Space}

/-- Functions which are smooth in the global chart are smooth functions of the slab. -/
theorem function_of_contDiff {f : ℝ × Space → ℝ}
    (hf : ContDiffOn ℝ ∞ f (side J.carrier Space)) : SmoothFunction J Space f := fun χ hχ => by
  have hs := (contMDiffOn_iff_contDiffOn.mp (contMDiffOn_symm_of_mem_maximalAtlas hχ)).comp
    (contDiff_snd (𝕜 := ℝ) (E := ℝ)).contDiffOn fun z (hz : z ∈ region J χ) => hz.2.2
  exact hf.comp (contDiff_fst.contDiffOn.prodMk hs) fun z hz => ⟨hz.1.1,mem_univ _⟩

/-- The value of a smooth screen tensor on smooth spatial fields is smooth. -/
theorem spatial_value_smooth {r : ℕ} {F : ℝ × Space → (ℝ × Space) [×r]→L[ℝ] ℝ}
    {Y : Fin r → ℝ × Space → Space} (hF : SmoothTensor J F)
    (hY : ∀ i, SmoothVector J fun q => ((0:ℝ),Y i q)) :
    SmoothFunction J Space fun q => F q fun i => ((0:ℝ),Y i q) :=
  function_of_contDiff (FixedFace.Projection.eval_smooth (tensor_contDiff hF)
    fun i => vector_contDiff (hY i))

section Slice

theorem length_eq_sqrt (v : Space) : D.length p v = √(D.slice p v v) := rfl

variable (hp : p.1 ∈ J.carrier)
include hp

/-- Cauchy's inequality in the slice metric. -/
theorem slice_abs_le (v w : Space) : |D.slice p v w| ≤ D.length p v * D.length p w := by
  have h₀ := PhaseSlab.slice_nonneg (D := D) hp
  have h₁ : (D.slice p v w) ^ 2 ≤ D.slice p v v * D.slice p w w :=
    LinearMap.BilinForm.apply_sq_le_of_symm (D.slice p).toBilinForm h₀
      ⟨(D.riemannian p.1 hp).symm p.2⟩ v w
  refine abs_le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  rw [mul_pow,length_eq_sqrt,length_eq_sqrt,Real.sq_sqrt (h₀ v),Real.sq_sqrt (h₀ w)]
  exact h₁

/-- The length of a column of an endomorphism of the slice in an adapted frame. -/
theorem Adapted.column_le {b : Basis (Fin 4) ℝ (ℝ × Space)} (hb : Adapted P θ p b)
    (A₀ : Space →L[ℝ] Space) (k : Fin 4) : D.length p (A₀ (b k).2) ≤ sliceLength D p A₀ := by
  refine (sq_le_sq₀ (Real.sqrt_nonneg _) (sliceLength_nonneg _)).mp ?_
  change D.length p (A₀ (b k).2) ^ 2 ≤ _
  rw [← PhaseSlab.vsize_slice D hp,sliceLength,FixedFace.turnObserver_basis hp _ hb.ortho]
  exact single_le_sum (f := fun i => vsize D p
    ((((ContinuousLinearMap.inr ℝ ℝ Space).comp A₀).comp (.snd ℝ ℝ Space)) (b i)) ^ 2)
    (fun _ _ => sq_nonneg _) (mem_univ k)

/-- `|∇E_i| ≤ |𝒜|` for the slice connection. -/
theorem SliceFrame.sliceLength_le (F : SliceFrame D) (i : Fin 3) :
    sliceLength D p ((covE D p (F.E i)).comp (.inr ℝ ℝ Space)) ≤ SliceFrame.size F.spatial p := by
  obtain ⟨c,-,hc⟩ := F.exists_basis_at hp
  refine le_trans (le_of_eq (Eq.symm ?_)) (F.nabla_le hp i hc)
  refine (Real.sqrt_eq_iff_eq_sq (sum_nonneg fun j _ => PhaseSlab.slice_nonneg hp _)
    (sliceLength_nonneg _)).mpr ?_
  rw [sliceLength_sq hp hc]
  refine sum_congr rfl fun j _ => ?_
  have h : ((covE D p (F.E i)).comp (.inr ℝ ℝ Space)) (c j) =
      PhaseSlab.nabla D hp (fun x => F.E i (p.1,x)) p.2 (c j) :=
    PhaseSlab.covE_slice D hp (F.smooth i) (c j)
  rw [h]

theorem SliceFrame.length_one (F : SliceFrame D) (i : Fin 3) : D.length p (F.E i p) = 1 := by
  rw [length_eq_sqrt,F.ortho p hp,if_pos rfl,Real.sqrt_one]

theorem normal_length_one : D.length p (PhaseSlab.normal P p θ) = 1 := by
  rw [length_eq_sqrt,PhaseSlab.normal_unit P hp (mem_univ θ),Real.sqrt_one]

variable {b : Basis (Fin 4) ℝ (ℝ × Space)} (hb : Adapted P θ p b)
include hb

/-- The slice derivative of `ΠE_i`, without the derivative of its normal coefficient. -/
theorem Adapted.frame_turn_le (F : SliceFrame D) {k : Fin 4} (hk : spatial (b k) = b k)
    (i : Fin 3) : D.length p (D.cov p (fun q => ((0:ℝ),F.E i q)) (b k) -
      D.slice p (F.E i p) (PhaseSlab.normal P p θ) • D.cov p (fun q => P.N q θ) (b k)).2 ≤
        SliceFrame.size F.spatial p + turnObserver D p (gradN P θ p) := by
  set a := D.slice p (F.E i p) (PhaseSlab.normal P p θ) with ha
  have h₁ : (D.cov p (fun q => ((0:ℝ),F.E i q)) (b k) - a • D.cov p (fun q => P.N q θ) (b k)).2 =
      covE D p (F.E i) (b k) + (-a) • covE D p (fun q => PhaseSlab.normal P q θ) (b k) := by
    rw [covE_snd hp,covE_snd hp,neg_smul,← sub_eq_add_neg]
    rfl
  have h₂ : |a| ≤ 1 := by
    refine (slice_abs_le hp _ _).trans_eq ?_
    rw [F.length_one hp,normal_length_one hp,one_mul]
  have h₃ : D.length p (covE D p (F.E i) (b k)) ≤ SliceFrame.size F.spatial p := by
    refine le_trans (le_of_eq ?_) ((hb.column_le hp ((covE D p (F.E i)).comp (.inr ℝ ℝ Space))
      k).trans (F.sliceLength_le hp i))
    exact congrArg (fun X => D.length p (covE D p (F.E i) X)) hk.symm
  have h₄ : D.length p (covE D p (fun q => PhaseSlab.normal P q θ) (b k)) ≤
      turnObserver D p (gradN P θ p) := by
    refine le_trans (le_of_eq ?_) (hb.column_le hp
      ((covE D p fun q => PhaseSlab.normal P q θ).comp (.inr ℝ ℝ Space)) k)
    exact congrArg (fun X => D.length p (covE D p (fun q => PhaseSlab.normal P q θ) X)) hk.symm
  rw [h₁]
  refine (PhaseSlab.length_add_le hp _ _).trans (add_le_add h₃ ?_)
  rw [PhaseSlab.length_smul,abs_neg]
  exact (mul_le_of_le_one_left (Real.sqrt_nonneg _) h₂).trans h₄

/-- The derivative of a frame entry along a unit vector tangent to the slice. -/
theorem Adapted.entry_rate_le (F : SliceFrame D) {k : Fin 4} (hk : spatial (b k) = b k)
    (i j : Fin 3) :
    |diff J (fun q => (P.jet q θ).chi ((0:ℝ),F.E i q) ((0:ℝ),F.E j q)) p (b k)| ≤
      P.size p θ (P.DP θ (fun q => two (P.jet q θ).chi) p (b k)) +
        2 * (P.size p θ (two (P.jet p θ).chi) *
          (SliceFrame.size F.spatial p + turnObserver D p (gradN P θ p))) := by
  let c : Fin 2 → Fin 3 := ![i,j]
  have hT := screen_tensor (chi_screen P) (mem_univ θ)
  have h : diff J (fun q => (P.jet q θ).chi ((0:ℝ),F.E i q) ((0:ℝ),F.E j q)) p (b k) = _ :=
    spatial_rule hT (Y := fun a => F.E (c a)) (fun a => F.smooth (c a)) hp (b k)
  rw [h]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (tensor_le hp (DP_pull hp (mem_univ θ) _ _) _).trans_eq ?_
    rw [prod_eq_one fun a _ => F.length_one hp (c a),mul_one]
  · refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun a _ => ?_).trans_eq
      ((Fin.sum_const 2 _).trans (by rw [nsmul_eq_mul,Nat.cast_ofNat])))
    refine (tensor_le hp (hT.screen p hp) _).trans
      (mul_le_mul_of_nonneg_left ?_ (P.size_nonneg _))
    refine (Fintype.prod_eq_single a fun a' ha' => ?_).trans_le ?_
    · rw [Function.update_of_ne ha']
      exact F.length_one hp (c a')
    · rw [Function.update_self]
      exact hb.frame_turn_le hp F hk (c a)

end Slice

/-- `|∇(χ(E_i,E_j))|` for one entry. -/
theorem entry_gradient_le (F : SliceFrame D) (hp : p.1 ∈ J.carrier) (i j : Fin 3) :
    D.length p (D.grad p fun q => (P.jet q θ).chi ((0:ℝ),F.E i q) ((0:ℝ),F.E j q)) ≤
      2 * (ordinaryLength P θ .nablaChi p + (ordinaryLength P θ .Lchi p +
        ordinaryLength P θ .Bchi p) / 2 + 2 * (ordinaryLength P θ .chi p *
          (SliceFrame.size F.spatial p + ordinaryLength P θ .gradN p))) := by
  obtain ⟨b,hb⟩ := exists_adapted hp P θ
  set f := fun q => (P.jet q θ).chi ((0:ℝ),F.E i q) ((0:ℝ),F.E j q) with hf
  let c : Fin 2 → Fin 3 := ![i,j]
  have hs : SmoothFunction J Space f :=
    spatial_value_smooth (screen_tensor (chi_screen P) (mem_univ θ)).smooth
      (Y := fun a => F.E (c a)) fun a => F.smooth (c a)
  set T := fun q => two (P.jet q θ).chi with hT
  have hn : ∀ m, 0 ≤ ordinaryLength P θ m p := fun m => ordinaryLength_nonneg P θ m p
  have hA : 0 ≤ SliceFrame.size F.spatial p := Real.sqrt_nonneg _
  have h₁ {X : ℝ × Space} (hX : P.proj p θ X = X) (hu : D.metric p X X = 1) :
      P.size p θ (P.DP θ T p X) ≤ ordinaryLength P θ .nablaChi p := by
    refine (hb.pair.nabla_le hp (mem_univ θ) hX T).trans_eq ?_
    rw [hu,Real.sqrt_one,one_mul]
    rfl
  have h₂ : P.size p θ (P.DP θ T p (b 3)) ≤
      (ordinaryLength P θ .Lchi p + ordinaryLength P θ .Bchi p) / 2 := by
    have e : b 3 = (1/2:ℝ) • (P.L p θ - P.B p θ) := by
      rw [hb.normal,PositivePhase.L,PositivePhase.B,add_sub_sub_cancel,← two_smul ℝ,smul_smul]
      norm_num
    have hd (Y : ℝ × Space) : P.DP θ T p Y = ((pullL (P.proj p θ)).comp
        (D.covT p fun p' => AngularGeometry.pull (P.proj p' θ) (T p'))) Y := rfl
    have e' : P.DP θ T p (b 3) = (1/2:ℝ) • (P.DP θ T p (P.L p θ) - P.DP θ T p (P.B p θ)) := by
      rw [e,hd,hd,hd,map_smul,map_sub]
    rw [e',P.size_smul,abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
    have := P.size_sub (P.DP θ T p (P.L p θ)) (P.DP θ T p (P.B p θ)) (p := p) (θ := θ)
    change _ ≤ (P.size p θ (P.DP θ T p (P.L p θ)) + P.size p θ (P.DP θ T p (P.B p θ))) / 2
    linarith
  set M := ordinaryLength P θ .nablaChi p + (ordinaryLength P θ .Lchi p +
    ordinaryLength P θ .Bchi p) / 2 + 2 * (ordinaryLength P θ .chi p *
      (SliceFrame.size F.spatial p + ordinaryLength P θ .gradN p)) with hM
  have hq : 0 ≤ 2 * (ordinaryLength P θ .chi p *
      (SliceFrame.size F.spatial p + ordinaryLength P θ .gradN p)) :=
    mul_nonneg zero_le_two (mul_nonneg (hn _) (add_nonneg hA (hn _)))
  have g₁ : |diff J f p (b 1)| ≤ M := (hb.entry_rate_le hp F (hb.spatial_one hp) i j).trans
    (add_le_add ((h₁ (hb.fix_one hp) (hb.pair.pair 0 0)).trans
      (le_add_of_nonneg_right (by linarith [hn .Lchi,hn .Bchi]))) le_rfl)
  have g₂ : |diff J f p (b 2)| ≤ M := (hb.entry_rate_le hp F (hb.spatial_two hp) i j).trans
    (add_le_add ((h₁ (hb.fix_two hp) (hb.pair.pair 1 1)).trans
      (le_add_of_nonneg_right (by linarith [hn .Lchi,hn .Bchi]))) le_rfl)
  have g₃ : |diff J f p (b 3)| ≤ M := (hb.entry_rate_le hp F hb.spatial_three i j).trans
    (add_le_add (h₂.trans (le_add_of_nonneg_left (hn _))) le_rfl)
  have hM₀ : 0 ≤ M := (abs_nonneg _).trans g₁
  refine (sq_le_sq₀ (Real.sqrt_nonneg _) (mul_nonneg zero_le_two hM₀)).mp ?_
  change D.length p (D.grad p f) ^ 2 ≤ _
  have e₁ : P.gradP θ f p (b 1) = diff J f p (b 1) := congrArg (diff J f p) (hb.fix_one hp)
  have e₂ : P.gradP θ f p (b 2) = diff J f p (b 2) := congrArg (diff J f p) (hb.fix_two hp)
  rw [hb.gradient_sq hp hs,hb.screen_one hp,e₁,e₂,← hb.normal]
  have k₁ := pow_le_pow_left₀ (abs_nonneg _) g₁ 2
  have k₂ := pow_le_pow_left₀ (abs_nonneg _) g₂ 2
  have k₃ := pow_le_pow_left₀ (abs_nonneg _) g₃ 2
  rw [sq_abs] at k₁ k₂ k₃
  nlinarith [sq_nonneg M]

/-- `|∇χ_fr|` is bounded by `|∇̸χ| + |D_L^Pχ| + |D_B^Pχ|` and `|χ|(|𝒜|+|∇N|)`. -/
theorem BufferSlab.slopeChi_le {S Λ : ℝ} (B : BufferSlab S Λ) (F : SliceFrame B.slab)
    (θ : Sphere) {p : ℝ × Space} (hp : p.1 ∈ Icc 0 S) : B.slopeChi F θ p ≤
      6 * (ordinaryLength B.phase θ .nablaChi p + (ordinaryLength B.phase θ .Lchi p +
        ordinaryLength B.phase θ .Bchi p) / 2 + 2 * (ordinaryLength B.phase θ .chi p *
          (SliceFrame.size F.spatial p + ordinaryLength B.phase θ .gradN p))) := by
  set M := ordinaryLength B.phase θ .nablaChi p + (ordinaryLength B.phase θ .Lchi p +
    ordinaryLength B.phase θ .Bchi p) / 2 + 2 * (ordinaryLength B.phase θ .chi p *
      (SliceFrame.size F.spatial p + ordinaryLength B.phase θ .gradN p)) with hM
  have h (i : Fin 3 × Fin 3) : B.slab.length p (B.slab.grad p (B.shearEntry F θ i.1 i.2)) ≤
      2 * M := entry_gradient_le F hp i.1 i.2
  have hM₀ : 0 ≤ 2 * M := (Real.sqrt_nonneg _).trans (h (0,0))
  refine (sq_le_sq₀ (B.arrayLength_nonneg p _) (by linarith)).mp ?_
  rw [B.arrayLength_sq hp]
  have h₁ (i : Fin 3 × Fin 3) : B.slab.slice p (B.slab.grad p (B.shearEntry F θ i.1 i.2))
      (B.slab.grad p (B.shearEntry F θ i.1 i.2)) ≤ (2 * M) ^ 2 := by
    rw [← Real.sq_sqrt (PhaseSlab.slice_nonneg (D := B.slab) hp _)]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (h i) 2
  refine (sum_le_sum fun i _ => h₁ i).trans_eq ?_
  rw [sum_const,card_univ,Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul]
  push_cast
  ring

end Curvature.Optical.Buffer
