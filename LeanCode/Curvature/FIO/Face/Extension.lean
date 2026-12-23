import Curvature.FIO.Face.Mixed
import Curvature.FIO.Face.Regular
import Curvature.Optical.Buffer.Angular.ShearGradient
import Curvature.Optical.MassiveShear.Residual.Fields
import Curvature.TransportCap.Screens

/-!
# The slice derivative of extended screen tensors

For Lemma `st:fd140-1:shear`. A screen tensor, extended by the orthogonal projection, has the slice
derivative `∇F̃`. It satisfies the product rule with the Levi-Civita connection of the slice, which
is the slot rule for `∇χ̃`. On screen vectors it is the projected derivative, and a normal slot
contributes `-F(…,∇_XN,…)`. Hence `|∇χ̃| ≤ 8(|∇_Pχ| + |∇_N^Pχ| + 2|χ||∇N|)`. The trace of the
projected derivative of χ is the derivative of τ.
-/

open Filter Finset MeasureTheory Module Set Manifold IsManifold
open scoped ContDiff ENNReal Manifold Topology
noncomputable section

namespace Curvature.FIO.Face

open Angular (Space Sphere)
open Bel.Null (Index axis)
open Chart (Form Lin)
open Function (update)
open Optical Optical.AngularGeometry Optical.AngularGeometry.NormalSlab
open Optical.Buffer (Adapted BufferSlab exists_adapted function_of_contDiff gradN ordinaryLength
  ordinaryLength_nonneg spatial_rule tensor_le vector_of_contDiff)
open Optical.FixedFace (turnObserver)
open Optical.MassiveShear (DP_pull chi_screen chiHat_screen screen_tensor)
open Slab (side)

/-! ### Extended screen tensors -/

section Extension
variable {J : Time.Domain} {D : NormalSlab J Space Space} {P : SpherePhase D} {θ : Sphere}
  {p : ℝ × Space} {r : ℕ} {F : ℝ × Space → (ℝ × Space) [×r]→L[ℝ] ℝ}

/-- The slice derivative of a tensor on spatial vectors, with the direction in the first slot. -/
def gradExt (D : NormalSlab J Space Space) (F : ℝ × Space → (ℝ × Space) [×r]→L[ℝ] ℝ)
    (p : ℝ × Space) : (ℝ × Space) [×(r+1)]→L[ℝ] ℝ :=
  AngularGeometry.pull Buffer.spatial (D.covT p F).uncurryLeft

theorem gradExt_apply (m : Fin (r+1) → ℝ × Space) : gradExt D F p m =
    D.covT p F ((0:ℝ),(m 0).2) fun i => ((0:ℝ),(m i.succ).2) := rfl

private theorem constant_smooth (v : Space) :
    SmoothVector J fun _ : ℝ × Space => ((0:ℝ),v) := vector_of_contDiff contDiffOn_const

/-- The derivative of a screen tensor on spatial vectors. The projected derivative sees the
components in the screen, and the normal component of a slot contributes `-F(…,𝐃_XN,…)`. -/
theorem covT_screen (hF : P.ScreenTensor θ F) (hp : p.1 ∈ J.carrier) (X : ℝ × Space)
    (y : Fin r → Space) : D.covT p F X (fun i => ((0:ℝ),y i)) =
      P.DP θ F p X (fun i => ((0:ℝ),y i)) -
        ∑ i, D.slice p (y i) (PhaseSlab.normal P p θ) *
          F p (update (fun i => ((0:ℝ),y i)) i (D.cov p (fun q => P.N q θ) X)) := by
  have hY (i : Fin r) : SmoothVector J fun _ : ℝ × Space => ((0:ℝ),y i) := constant_smooth (y i)
  have h₁ := NormalSlab.eval_rule D hF.smooth (Y := fun i _ => ((0:ℝ),y i)) hY hp X
  have h₂ := spatial_rule hF (Y := fun i _ => y i) hY hp X
  have h₃ (i : Fin r) : F p (update (fun i => ((0:ℝ),y i)) i
      (D.cov p (fun _ => ((0:ℝ),y i)) X -
        D.slice p (y i) (PhaseSlab.normal P p θ) • D.cov p (fun q => P.N q θ) X)) =
      F p (update (fun i => ((0:ℝ),y i)) i (D.cov p (fun _ => ((0:ℝ),y i)) X)) -
        D.slice p (y i) (PhaseSlab.normal P p θ) *
          F p (update (fun i => ((0:ℝ),y i)) i (D.cov p (fun q => P.N q θ) X)) := by
    rw [(F p).map_update_sub,(F p).map_update_smul,smul_eq_mul]
  simp only [h₃,Finset.sum_sub_distrib] at h₂
  linarith [h₁.symm.trans h₂]

/-- The values of the slice derivative along one vector of an adapted basis. -/
theorem covT_entry_le (hF : P.ScreenTensor θ F) (hp : p.1 ∈ J.carrier)
    {b : Basis (Fin 4) ℝ (ℝ × Space)} (hb : Adapted P θ p b) {k : Fin 4}
    (hk : Buffer.spatial (b k) = b k) {y : Fin r → Space} (hy : ∀ i, D.length p (y i) ≤ 1) :
    |D.covT p F (b k) fun i => ((0:ℝ),y i)| ≤ P.size p θ (P.DP θ F p (b k)) +
      r * (P.size p θ (F p) * turnObserver D p (gradN P θ p)) := by
  have hn : 0 ≤ turnObserver D p (gradN P θ p) := FixedFace.turnObserver_nonneg _
  have hl (v : Space) : 0 ≤ D.length p v := Real.sqrt_nonneg _
  have hN : D.length p (D.cov p (fun q => P.N q θ) (b k)).2 ≤ turnObserver D p (gradN P θ p) := by
    refine le_trans (le_of_eq ?_) (hb.column_le hp
      ((PhaseSlab.covE D p fun q => PhaseSlab.normal P q θ).comp (.inr ℝ ℝ Space)) k)
    refine (congrArg (D.length p) (Buffer.covE_snd hp (fun q => PhaseSlab.normal P q θ)
      (b k))).symm.trans ?_
    exact congrArg (fun X => D.length p (PhaseSlab.covE D p (fun q => PhaseSlab.normal P q θ) X))
      hk.symm
  rw [covT_screen hF hp]
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · refine (tensor_le hp (DP_pull hp (mem_univ θ) _ _) _).trans ?_
    exact mul_le_of_le_one_right (P.size_nonneg _)
      (prod_le_one (fun i _ => hl _) fun i _ => hy i)
  · refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ => ?_).trans_eq
      ((Finset.sum_const _).trans (by rw [card_univ,Fintype.card_fin,nsmul_eq_mul])))
    have h₁ : |D.slice p (y i) (PhaseSlab.normal P p θ)| ≤ 1 := by
      refine (Buffer.slice_abs_le hp _ _).trans ?_
      rw [Buffer.normal_length_one hp,mul_one]
      exact hy i
    rw [abs_mul]
    refine (mul_le_of_le_one_left (abs_nonneg _) h₁).trans
      ((tensor_le hp (hF.screen p hp) _).trans (mul_le_mul_of_nonneg_left ?_ (P.size_nonneg _)))
    rw [← Finset.mul_prod_erase univ _ (mem_univ i),Function.update_self]
    refine (mul_le_of_le_one_right (hl _) (prod_le_one (fun j _ => hl _) fun j hj => ?_)).trans hN
    rw [Function.update_of_ne (ne_of_mem_erase hj)]
    exact hy j

/-- The projected derivative along the normal of the section. -/
theorem DP_normal_le (θ : Sphere) (F : ℝ × Space → (ℝ × Space) [×r]→L[ℝ] ℝ) (p : ℝ × Space) :
    P.size p θ (P.DP θ F p (P.N p θ)) ≤
      (P.size p θ (P.DP θ F p (P.L p θ)) + P.size p θ (P.DP θ F p (P.B p θ))) / 2 := by
  have e : P.N p θ = (1/2:ℝ) • (P.L p θ - P.B p θ) := by
    rw [PositivePhase.L,PositivePhase.B,add_sub_sub_cancel,← two_smul ℝ,smul_smul]
    norm_num
  have hd (Y : ℝ × Space) : P.DP θ F p Y = ((PositivePhase.pullL (P.proj p θ)).comp
      (D.covT p fun p' => AngularGeometry.pull (P.proj p' θ) (F p'))) Y := rfl
  have e' : P.DP θ F p (P.N p θ) =
      (1/2:ℝ) • (P.DP θ F p (P.L p θ) - P.DP θ F p (P.B p θ)) := by
    rw [e,hd,hd,hd,map_smul,map_sub]
  rw [e',P.size_smul,abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
  have := P.size_sub (P.DP θ F p (P.L p θ)) (P.DP θ F p (P.B p θ)) (p := p) (θ := θ)
  linarith

/-- The full slice derivative of an extended screen tensor is bounded by the section derivative,
the projected normal derivative and the turning of the normal. -/
theorem gradExt_le (hF : P.ScreenTensor θ F) (hp : p.1 ∈ J.carrier) :
    PhaseSlab.size D p (gradExt D F p) ≤ 2 ^ (r+1) * (P.size p θ (P.nabla θ F p) +
      P.size p θ (P.DP θ F p (P.N p θ)) +
        r * (P.size p θ (F p) * turnObserver D p (gradN P θ p))) := by
  obtain ⟨b,hb⟩ := exists_adapted hp P θ
  have hn : 0 ≤ turnObserver D p (gradN P θ p) := FixedFace.turnObserver_nonneg _
  have hq : 0 ≤ (r:ℝ) * (P.size p θ (F p) * turnObserver D p (gradN P θ p)) :=
    mul_nonneg r.cast_nonneg (mul_nonneg (P.size_nonneg _) hn)
  set M := P.size p θ (P.nabla θ F p) + P.size p θ (P.DP θ F p (P.N p θ)) +
    r * (P.size p θ (F p) * turnObserver D p (gradN P θ p)) with hM
  have hM₀ : 0 ≤ M := add_nonneg (add_nonneg (P.size_nonneg _) (P.size_nonneg _)) hq
  have hl (k : Fin 4) : D.length p (b k).2 ≤ 1 := by
    have h₁ : D.length p (b k).2 ^ 2 ≤ PhaseSlab.vsize D p (b k) ^ 2 := by
      rw [Buffer.length_eq_sqrt,Real.sq_sqrt (PhaseSlab.slice_nonneg hp _),
        PhaseSlab.vsize_sq D hp,PhaseSlab.observer_split D hp]
      nlinarith [mul_self_nonneg (D.n p * (b k).1)]
    have h₂ : PhaseSlab.vsize D p (b k) ^ 2 = 1 := by
      rw [PhaseSlab.vsize_sq D hp]
      exact (hb.ortho k k).trans (if_pos rfl)
    exact (sq_le_one_iff₀ (Real.sqrt_nonneg _)).mp (h₁.trans h₂.le)
  have h₁ {X : ℝ × Space} (hX : P.proj p θ X = X) (hu : D.metric p X X = 1) :
      P.size p θ (P.DP θ F p X) ≤ P.size p θ (P.nabla θ F p) := by
    refine (hb.pair.nabla_le hp (mem_univ θ) hX F).trans_eq ?_
    rw [hu,Real.sqrt_one,one_mul]
  have h₂ (k : Fin 4) (hk : k ≠ 0) : Buffer.spatial (b k) = b k ∧
      P.size p θ (P.DP θ F p (b k)) ≤
        P.size p θ (P.nabla θ F p) + P.size p θ (P.DP θ F p (P.N p θ)) := by
    fin_cases k
    · exact absurd rfl hk
    · exact ⟨hb.spatial_one hp,(h₁ (hb.fix_one hp) (hb.pair.pair 0 0)).trans
        (le_add_of_nonneg_right (P.size_nonneg _))⟩
    · exact ⟨hb.spatial_two hp,(h₁ (hb.fix_two hp) (hb.pair.pair 1 1)).trans
        (le_add_of_nonneg_right (P.size_nonneg _))⟩
    · refine ⟨hb.spatial_three,?_⟩
      change P.size p θ (P.DP θ F p (b 3)) ≤ _
      rw [hb.normal]
      exact le_add_of_nonneg_left (P.size_nonneg _)
  have h₃ (I : Fin (r+1) → Fin 4) : ‖gradExt D F p fun i => b (I i)‖ ≤ M := by
    rw [Real.norm_eq_abs,gradExt_apply]
    by_cases hk : I 0 = 0
    · have h₄ : ((0:ℝ),(b (I 0)).2) = (0 : ℝ × Space) := by
        rw [hk]
        exact hb.spatial_zero
      rw [h₄,map_zero,zero_apply,abs_zero]
      exact hM₀
    · obtain ⟨hs,h₄⟩ := h₂ (I 0) hk
      have h₅ : ((0:ℝ),(b (I 0)).2) = b (I 0) := hs
      rw [h₅]
      exact (covT_entry_le hF hp hb hs fun i => hl (I i.succ)).trans (add_le_add h₄ le_rfl)
  refine (sq_le_sq₀ (PhaseSlab.size_nonneg D _) (mul_nonneg (by positivity) hM₀)).mp ?_
  rw [PhaseSlab.size_sq D hp hb.ortho]
  refine (sum_le_sum fun I _ => pow_le_pow_left₀ (norm_nonneg _) (h₃ I) 2).trans_eq ?_
  rw [Finset.sum_const,card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,nsmul_eq_mul,
    mul_pow,← pow_mul,mul_comm (r+1) 2,pow_mul]
  norm_num

end Extension

/-! ### The extended shear -/

section Shear
variable {S K : ℝ} {B : BufferSlab S K} {θ : Sphere} {p : ℝ × Space} (hp : p.1 ∈ Icc 0 S)

local notation "Jt" => Time.Domain.closedInterval B.pos

theorem gradChi_eq : gradChi B θ p =
    gradExt B.slab (fun q => two (B.phase.jet q θ).chi) p := rfl

include hp

/-- The spacetime connection may be replaced by the slice connection in a slot of `χ̃`. -/
private theorem chi_connection {Y : ℝ × Space → Space}
    (hY : SmoothVector Jt fun q => ((0:ℝ),Y q)) (v : Space) (Z : ℝ × Space) :
    (B.phase.jet p θ).chi (B.slab.cov p (fun q => ((0:ℝ),Y q)) ((0:ℝ),v)) Z =
      (B.phase.jet p θ).chi ((0:ℝ),PhaseSlab.nabla B.slab hp (fun x => Y (p.1,x)) p.2 v) Z := by
  have h := PhaseSlab.covE_projection B.slab hp Y ((0:ℝ),v)
  rw [PhaseSlab.covE_slice B.slab hp hY v] at h
  rw [h,map_add,map_smul,TransportCap.chi_T B.phase hp (mem_univ θ),smul_zero,add_zero]

/-- **The slot rule for `∇χ̃`.** For smooth slice fields `Y,Z` on the closed slab and a slice vector
`v`, `(∇_vχ̃)(Y,Z) = v(χ̃(Y,Z)) - χ̃(∇_vY,Z) - χ̃(Y,∇_vZ)` with the Levi-Civita connection of
`g_t`. -/
theorem gradChi_rule {Y Z : ℝ × Space → Space} (hY : SmoothVector Jt fun q => ((0:ℝ),Y q))
    (hZ : SmoothVector Jt fun q => ((0:ℝ),Z q)) (v : Space) :
    gradChi B θ p ![((0:ℝ),v),((0:ℝ),Y p),((0:ℝ),Z p)] =
      diff Jt (fun q => chiTilde B θ q (Y q) (Z q)) p ((0:ℝ),v) -
        chiTilde B θ p (PhaseSlab.nabla B.slab hp (fun x => Y (p.1,x)) p.2 v) (Z p) -
        chiTilde B θ p (Y p) (PhaseSlab.nabla B.slab hp (fun x => Z (p.1,x)) p.2 v) := by
  let W : Fin 2 → ℝ × Space → ℝ × Space := ![fun q => ((0:ℝ),Y q),fun q => ((0:ℝ),Z q)]
  have hW (i : Fin 2) : SmoothVector Jt (W i) := by
    fin_cases i
    · exact hY
    · exact hZ
  have h := NormalSlab.eval_rule B.slab
    (screen_tensor (chi_screen B.phase) (mem_univ θ)).smooth hW hp ((0:ℝ),v)
  rw [Fin.sum_univ_two] at h
  have h₀ : gradChi B θ p ![((0:ℝ),v),((0:ℝ),Y p),((0:ℝ),Z p)] =
      B.slab.covT p (fun q => two (B.phase.jet q θ).chi) ((0:ℝ),v) fun i => W i p := by
    rw [gradChi_eq,gradExt_apply]
    refine congrArg _ (funext fun i => ?_)
    fin_cases i <;> rfl
  have ht (m : Fin 2 → ℝ × Space) :
      two (B.phase.jet p θ).chi m = (B.phase.jet p θ).chi (m 0) (m 1) := rfl
  have h₁ : two (B.phase.jet p θ).chi (update (fun i => W i p) 0
      (B.slab.cov p (W 0) ((0:ℝ),v))) =
      chiTilde B θ p (PhaseSlab.nabla B.slab hp (fun x => Y (p.1,x)) p.2 v) (Z p) := by
    rw [ht,Function.update_self,Function.update_of_ne one_ne_zero]
    exact chi_connection hp hY v ((0:ℝ),Z p)
  have h₂ : two (B.phase.jet p θ).chi (update (fun i => W i p) 1
      (B.slab.cov p (W 1) ((0:ℝ),v))) =
      chiTilde B θ p (Y p) (PhaseSlab.nabla B.slab hp (fun x => Z (p.1,x)) p.2 v) := by
    rw [ht,Function.update_self,Function.update_of_ne zero_ne_one,
      TransportCap.chi_symmetric B.phase hp (mem_univ θ)]
    exact (chi_connection hp hZ v ((0:ℝ),Y p)).trans
      (TransportCap.chi_symmetric B.phase hp (mem_univ θ) _ _)
  have h₃ : (fun q => two (B.phase.jet q θ).chi fun i => W i q) =
      fun q => chiTilde B θ q (Y q) (Z q) := rfl
  rw [h₁,h₂,h₃] at h
  rw [h₀]
  linarith

omit hp in
private theorem space_derivative (f : Space → ℝ) (x v : Space) :
    mvfderiv 𝓘(ℝ,Space) f x v = fderiv ℝ f x v :=
  congrArg (fun L : Space →L[ℝ] ℝ => L v) mfderiv_eq_fderiv

omit hp in
/-- **The slot rule for `∇χ̃` on one slice.** For smooth vector fields `Y,Z` of the slice `Σ_t`,
`(∇_vχ̃)(Y,Z) = v(χ̃(Y,Z)) - χ̃(∇_vY,Z) - χ̃(Y,∇_vZ)`, the caps included. -/
theorem gradChi_slice {t : ℝ} (ht : t ∈ Icc 0 S) {Y Z : Space → Space} (hY : ContDiff ℝ ∞ Y)
    (hZ : ContDiff ℝ ∞ Z) (x v : Space) :
    gradChi B θ (t,x) ![((0:ℝ),v),((0:ℝ),Y x),((0:ℝ),Z x)] =
      fderiv ℝ (fun x => chiTilde B θ (t,x) (Y x) (Z x)) x v -
        chiTilde B θ (t,x) (PhaseSlab.nabla B.slab ht Y x v) (Z x) -
        chiTilde B θ (t,x) (Y x) (PhaseSlab.nabla B.slab ht Z x v) := by
  have hc {W : Space → Space} (hW : ContDiff ℝ ∞ W) :
      SmoothVector Jt fun q : ℝ × Space => ((0:ℝ),W q.2) :=
    vector_of_contDiff (contDiffOn_const.prodMk (hW.comp contDiff_snd).contDiffOn)
  let W : Fin 2 → ℝ × Space → Space := ![fun q => Y q.2,fun q => Z q.2]
  have hW (i : Fin 2) : SmoothVector Jt fun q => ((0:ℝ),W i q) := by
    fin_cases i
    · exact hc hY
    · exact hc hZ
  have hs' := Buffer.spatial_value_smooth
    (screen_tensor (chi_screen B.phase) (mem_univ θ)).smooth hW
  have he : (fun q => two (B.phase.jet q θ).chi fun i => ((0:ℝ),W i q)) =
      fun q => chiTilde B θ q (Y q.2) (Z q.2) := rfl
  rw [he] at hs'
  have h := gradChi_rule (B := B) (θ := θ) (p := (t,x)) ht (hc hY) (hc hZ) v
  have hd := (PhaseSlab.diff_slice (p := (t,x)) hs' ht B.slab v).trans (space_derivative _ _ _)
  rw [hd] at h
  exact h

/-- `|∇χ̃| ≤ 8(|∇_Pχ| + |∇_N^Pχ| + 2|χ||∇N|)`. -/
theorem gradChi_le : PhaseSlab.size B.slab p (gradChi B θ p) ≤
    8 * (ordinaryLength B.phase θ .nablaChi p +
      B.phase.size p θ (B.phase.DP θ (fun q => two (B.phase.jet q θ).chi) p (B.phase.N p θ)) +
        2 * (ordinaryLength B.phase θ .chi p * ordinaryLength B.phase θ .gradN p)) := by
  have h := gradExt_le (screen_tensor (chi_screen B.phase) (mem_univ θ)) (D := B.slab) (θ := θ) hp
  norm_num at h
  exact h

/-! ### The trace -/

omit hp in
private theorem trace_split {T T' G : (ℝ × Space) [×2]→L[ℝ] ℝ} {e : Index → ℝ × Space} {c : ℝ}
    (h : T = T' + c • G) (hG : ∀ a, G ![e a,e a] = 1) (h₀ : T' ![e 0,e 0] + T' ![e 1,e 1] = 0) :
    T ![e 0,e 0] + T ![e 1,e 1] = 2 * c := by
  rw [h]
  simp only [add_apply,smul_apply,smul_eq_mul,hG]
  linarith

private theorem trace_zero {T : (ℝ × Space) [×2]→L[ℝ] ℝ} {e : Index → ℝ × Space}
    (h : B.phase.ScreenPair p θ e) (hT : AngularGeometry.pull (B.phase.proj p θ) T = T)
    (hs : (B.phase.jet p θ).stf T = T) : T ![e 0,e 0] + T ![e 1,e 1] = 0 := by
  have h₂ := MassiveShear.stf_pair hp (mem_univ θ) h hT 0 0
  rw [hs,if_pos rfl,Fin.sum_univ_two] at h₂
  linarith

private theorem diagonal_le {T : (ℝ × Space) [×2]→L[ℝ] ℝ} {e : Index → ℝ × Space}
    (h : B.phase.ScreenPair p θ e) (hT : AngularGeometry.pull (B.phase.proj p θ) T = T)
    (a : Index) : |T ![e a,e a]| ≤ B.phase.size p θ T := by
  have hl : B.slab.length p (e a).2 = 1 := by
    have h₁ : B.slab.metric p (B.slab.T p) (e a) = 0 := (B.phase.mem_plane.mp (h.mem a)).1
    have h₂ : (e a).1 = 0 := Adapted.fst_of hp h₁
    have h₃ : B.slab.metric p (e a) (e a) = 1 := (h.pair a a).trans (if_pos rfl)
    rw [PhaseSlab.metric_slice,h₂] at h₃
    rw [Buffer.length_eq_sqrt,show B.slab.slice p (e a).2 (e a).2 = 1 by linarith,Real.sqrt_one]
  refine (tensor_le hp hT ![e a,e a]).trans_eq ?_
  rw [Fin.prod_univ_two]
  change _ * (B.slab.length p (e a).2 * B.slab.length p (e a).2) = _
  rw [hl,mul_one,mul_one]

/-- `Xτ` is the trace of the projected derivative of χ, hence `|Xτ| ≤ 2|D_X^Pχ|`. -/
theorem tau_slope_le (X : ℝ × Space) : |diff Jt (fun q => PhaseSlab.tau B.phase q θ) p X| ≤
    2 * B.phase.size p θ (B.phase.DP θ (fun q => two (B.phase.jet q θ).chi) p X) := by
  have hθ := mem_univ θ
  obtain ⟨b,hb⟩ := exists_adapted hp B.phase θ
  have hs (q : ℝ × Space) (hq : q.1 ∈ Icc 0 S) : (B.phase.jet q θ).stf
      (two (PhaseSlab.chiHat B.phase q θ)) = two (PhaseSlab.chiHat B.phase q θ) := by
    rw [MassiveShear.chiHat_stf B.phase hq hθ]
    exact MassiveShear.stf_idem hq hθ ((chi_screen B.phase).screen q hq θ hθ)
  have h₁ := trace_zero hp hb.pair
    (DP_pull hp hθ (fun q => two (PhaseSlab.chiHat B.phase q θ)) X)
    (MassiveShear.DP_traceFree hp hθ (chiHat_screen B.phase) hs X)
  have hg (a : Index) : two (B.phase.jet p θ).gamma ![axis b a,axis b a] = 1 := by
    change B.slab.metric p ((B.phase.jet p θ).proj (axis b a))
      ((B.phase.jet p θ).proj (axis b a)) = 1
    have hf : (B.phase.jet p θ).proj (axis b a) = axis b a := hb.pair.fix hp hθ a
    rw [hf]
    exact (hb.pair.pair a a).trans (if_pos rfl)
  have h₂ := trace_split (Buffer.DP_chi B.phase θ hp X) hg h₁
  have h₃ := diagonal_le hp hb.pair (DP_pull hp hθ (fun q => two (B.phase.jet q θ).chi) X)
  rw [mul_div_cancel₀ _ (two_ne_zero' ℝ)] at h₂
  rw [← h₂]
  exact (abs_add_le _ _).trans (by linarith [h₃ 0,h₃ 1])

/-- `|∇τ| ≤ 4(|∇_Pχ| + |∇_N^Pχ|)`. -/
theorem gradtau_le : ordinaryLength B.phase θ .gradtau p ≤ 4 *
    (ordinaryLength B.phase θ .nablaChi p +
      B.phase.size p θ (B.phase.DP θ (fun q => two (B.phase.jet q θ).chi) p
        (B.phase.N p θ))) := by
  obtain ⟨b,hb⟩ := exists_adapted hp B.phase θ
  set M := ordinaryLength B.phase θ .nablaChi p + B.phase.size p θ
    (B.phase.DP θ (fun q => two (B.phase.jet q θ).chi) p (B.phase.N p θ)) with hM
  have h₀ : 0 ≤ ordinaryLength B.phase θ .nablaChi p := ordinaryLength_nonneg _ _ _ _
  have h₁ : 0 ≤ B.phase.size p θ
    (B.phase.DP θ (fun q => two (B.phase.jet q θ).chi) p (B.phase.N p θ)) := B.phase.size_nonneg _
  have hM₀ : 0 ≤ M := add_nonneg h₀ h₁
  have h₂ {X : ℝ × Space} (hX : B.phase.proj p θ X = X) (hu : B.slab.metric p X X = 1) :
      |diff Jt (fun q => PhaseSlab.tau B.phase q θ) p X| ≤ 2 * M := by
    refine (tau_slope_le hp X).trans (mul_le_mul_of_nonneg_left ?_ zero_le_two)
    refine (hb.pair.nabla_le hp (mem_univ θ) hX _).trans ?_
    rw [hu,Real.sqrt_one,one_mul]
    exact le_add_of_nonneg_right h₁
  have h₃ : |diff Jt (fun q => PhaseSlab.tau B.phase q θ) p (B.phase.N p θ)| ≤ 2 * M :=
    (tau_slope_le hp _).trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left h₀) zero_le_two)
  have h₄ : SmoothFunction Jt Space fun q => PhaseSlab.tau B.phase q θ :=
    PhaseSlab.joint_slab Dispersive.Rays.joint_tau (mem_univ θ)
  refine (sq_le_sq₀ (Real.sqrt_nonneg _) (mul_nonneg (by norm_num) hM₀)).mp ?_
  change B.slab.length p (B.slab.grad p fun q => PhaseSlab.tau B.phase q θ) ^ 2 ≤ _
  have e₁ : B.phase.gradP θ (fun q => PhaseSlab.tau B.phase q θ) p (b 1) =
    diff Jt (fun q => PhaseSlab.tau B.phase q θ) p (b 1) := congrArg (diff Jt _ p) (hb.fix_one hp)
  have e₂ : B.phase.gradP θ (fun q => PhaseSlab.tau B.phase q θ) p (b 2) =
    diff Jt (fun q => PhaseSlab.tau B.phase q θ) p (b 2) := congrArg (diff Jt _ p) (hb.fix_two hp)
  rw [hb.gradient_sq hp h₄,hb.screen_one hp,e₁,e₂]
  have k₁ := pow_le_pow_left₀ (abs_nonneg _) (h₂ (hb.fix_one hp) (hb.pair.pair 0 0)) 2
  have k₂ := pow_le_pow_left₀ (abs_nonneg _) (h₂ (hb.fix_two hp) (hb.pair.pair 1 1)) 2
  have k₃ := pow_le_pow_left₀ (abs_nonneg _) h₃ 2
  rw [sq_abs] at k₁ k₂ k₃
  nlinarith [sq_nonneg M]

end Shear
end Curvature.FIO.Face
