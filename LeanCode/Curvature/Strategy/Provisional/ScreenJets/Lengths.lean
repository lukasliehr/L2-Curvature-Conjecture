import Curvature.Dispersive.Rays.Fields
import Curvature.Strategy.Provisional.Exterior

/-!
# Entries and lengths of covariant tensors

For Lemma `st:fd152-3:screen-jets`. The value of a tensor on given vectors is at most its observer
length times the lengths of the vectors. A bound for all Cartesian entries bounds the Euclidean
length of the array. If `g` is at most `Λ⁻¹` below the Euclidean metric, then a `g`-orthonormal
frame `v_B` of a screen satisfies `Σ_B⟨u,v_B⟩² ≤ Λ|u|²`, and slot by slot the screen length of a
rank `m` tensor is at most `Λ^{m/2}` times its Cartesian length.
-/

open Finset Module
open scoped ContDiff Manifold RealInnerProductSpace
noncomputable section

namespace Curvature.Strategy.Provisional.ScreenJets

open Angular (Space Sphere)
open Dispersive.Rays (TransportedDatum axis size_screen)
open Optical.AngularGeometry
open Optical.PhaseSlab (size vsize observer observerBasis observerBasis_ortho size_sq vsize_sq
  ScreenFrame exists_frame metric_slice)

variable {r : ℕ}

section Values

variable {J : Time.Domain} {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M] {D : NormalSlab J E M}
    {p : ℝ × M}

/-- Cauchy's inequality for the values of a tensor in the observer metric. -/
theorem apply_le (hp : p.1 ∈ J.carrier) (F : (ℝ × E) [×r]→L[ℝ] ℝ) (m : Fin r → ℝ × E) :
    |F m| ≤ size D p F * ∏ i, vsize D p (m i) := by
  have hb := observerBasis_ortho D hp
  set b := observerBasis D p
  have h₀ : F m = ∑ x : Fin r → Fin 4, (∏ i, b.repr (m i) (x i)) * F fun i => b (x i) := by
    conv_lhs => rw [show m = fun i => ∑ a, b.repr (m i) a • b a from
      funext fun i => (b.sum_repr (m i)).symm,F.map_sum]
    exact sum_congr rfl fun x _ =>
      F.map_smul_univ (fun i => b.repr (m i) (x i)) fun i => b (x i)
  have h₁ : ∑ x : Fin r → Fin 4, (∏ i, b.repr (m i) (x i)) ^ 2 =
      (∏ i, vsize D p (m i)) ^ 2 := by
    rw [← prod_pow]
    calc
      _ = ∏ i, ∑ a, b.repr (m i) a ^ 2 := by
        rw [prod_univ_sum,Fintype.piFinset_univ]
        exact sum_congr rfl fun x _ => (prod_pow _ _ _).symm
      _ = _ := prod_congr rfl fun i _ => by
        rw [vsize_sq D hp]
        exact (hb.squared (m i)).symm
  have h₂ : size D p F ^ 2 = ∑ x : Fin r → Fin 4, (F fun i => b (x i)) ^ 2 := by
    rw [size_sq D hp hb]
    exact sum_congr rfl fun x _ => sq_abs _
  refine abs_le_of_sq_le_sq ?_ (mul_nonneg (Optical.PhaseSlab.size_nonneg D F)
    (prod_nonneg fun i _ => Real.sqrt_nonneg _))
  rw [h₀,mul_pow,h₂,← h₁,mul_comm]
  exact sum_mul_sq_le_sq_mul_sq univ _ _

end Values

section Families

variable {V ι κ : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι] [Fintype κ]

/-- The entries of a tensor in a family of vectors. -/
def entry (e : κ → V) (F : V [×r]→L[ℝ] ℝ) (I : Fin r → κ) : ℝ := F (e ∘ I)

/-- A bound of all entries bounds the array. -/
theorem array_le {e : κ → V} {F : V [×r]→L[ℝ] ℝ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ a : Fin r → κ, |entry e F a| ≤ c) :
    frameLength e F ≤ (Fintype.card κ : ℝ)^r * c := by
  rw [frameLength_eq]
  refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
  have h₁ : ∑ a : Fin r → κ, F (e ∘ a)^2 ≤ (Fintype.card κ : ℝ)^r * c^2 := by
    refine (sum_le_card_nsmul univ _ (c^2) fun a _ => ?_).trans_eq ?_
    · exact (sq_abs _).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) (h a) 2)
    · simp
  refine h₁.trans ?_
  rw [mul_pow]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg c)
  rcases Nat.eq_zero_or_pos (Fintype.card κ) with h₂ | h₂
  · rw [h₂]
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · simp
    · simp [hr.ne']
  · have h₃ : (1:ℝ) ≤ (Fintype.card κ : ℝ)^r := one_le_pow₀ (by exact_mod_cast h₂)
    nlinarith

/-- Comparison of the square sums of covectors gives the comparison for all ranks. -/
theorem frameLength_le {e : ι → V} {f : κ → V} {Λ : ℝ} (hΛ : 0 ≤ Λ)
    (h : ∀ U : V →L[ℝ] ℝ, ∑ a, U (e a) ^ 2 ≤ Λ * ∑ a, U (f a) ^ 2) (F : V [×r]→L[ℝ] ℝ) :
    frameLength e F ≤ √Λ ^ r * frameLength f F := by
  have key : ∀ (r : ℕ) (F : V [×r]→L[ℝ] ℝ),
      frameLength e F ^ 2 ≤ Λ^r * frameLength f F ^ 2 := by
    intro r
    induction r with
    | zero =>
      intro F
      rw [frameLength_sq,frameLength_sq,Fintype.sum_unique,Fintype.sum_unique,pow_zero,one_mul]
      exact (congrArg (F · ^ 2) (Subsingleton.elim _ _)).le
    | succ r ih =>
      intro F
      have hc (g : V) : ∑ x : Fin r → ι, F ((0 : Fin (r+1)).insertNth g (e ∘ x) :
          Fin (r+1) → V) ^ 2 ≤ Λ^r * ∑ x : Fin r → κ, F ((0 : Fin (r+1)).insertNth g (f ∘ x) :
          Fin (r+1) → V) ^ 2 := by
        have := ih (curry V 0 F g)
        rwa [frameLength_sq,frameLength_sq] at this
      have hl (x : Fin r → κ) : ∑ c, F ((0 : Fin (r+1)).insertNth (e c) (f ∘ x) :
          Fin (r+1) → V) ^ 2 ≤ Λ * ∑ c, F ((0 : Fin (r+1)).insertNth (f c) (f ∘ x) :
          Fin (r+1) → V) ^ 2 :=
        h ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin r => V) ℝ (f ∘ x)).comp (curry V 0 F))
      rw [frameLength_slot e 0,frameLength_slot f 0,sum_comm]
      refine (sum_le_sum fun c _ => hc (e c)).trans ?_
      rw [← mul_sum,sum_comm,pow_succ,mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hΛ r)
      rw [mul_sum]
      exact sum_le_sum fun x _ => hl x
  refine (pow_le_pow_iff_left₀ (frameLength_nonneg e F)
    (mul_nonneg (pow_nonneg (Real.sqrt_nonneg _) _) (frameLength_nonneg f F)) two_ne_zero).mp ?_
  rw [mul_pow,← pow_mul,mul_comm r 2,pow_mul,Real.sq_sqrt hΛ]
  exact key r F

end Families

section Entries

variable {E κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (e : κ → ℝ × E)

/-- The entries of a tensor are its values on the vectors of the family. -/
theorem entry_eq (F : (ℝ × E) [×r]→L[ℝ] ℝ) (I : Fin r → κ) {m : Fin r → ℝ × E} (h : e ∘ I = m) :
    entry e F I = F m := h ▸ rfl

/-- The first slot of an entry split off. -/
theorem entry_cons (F : (ℝ × E) [×(r+1)]→L[ℝ] ℝ) (I : Fin (r+1) → κ) :
    entry e F I = F (Fin.cons (e (I 0)) (e ∘ Fin.tail I)) :=
  congrArg F (Fin.cons_self_tail (e ∘ I)).symm

theorem entry_two (F : Chart.Form (ℝ × E)) (I : Fin 2 → κ) :
    entry e (two F) I = F (e (I 0)) (e (I 1)) := rfl

theorem entry_one (a : (ℝ × E) →L[ℝ] ℝ) (I : Fin 1 → κ) : entry e (one a) I = a (e (I 0)) := rfl

theorem entry_scalar (c : ℝ) (I : Fin 0 → κ) :
    entry e (Dispersive.Rays.scalar (ℝ × E) c) I = c := rfl

end Entries

theorem axis_norm (i : Fin 3) : ‖(axis i).2‖ ≤ 1 := by
  change ‖(EuclideanSpace.single i 1 : Space)‖ ≤ 1
  simp

/-! ### The screen lengths of a transported datum -/

variable {S : ℝ} (T : TransportedDatum S) {t : ℝ} {x : Space} {Λ : ℝ}

/-- Bessel's inequality for a frame which is orthonormal for a metric comparable to the
Euclidean one. -/
theorem bessel {κ : Type*} [Fintype κ] [DecidableEq κ] {g : Chart.Form Space} (hΛ : 0 < Λ)
    (hg : ∀ v : Space, Λ⁻¹ * ‖v‖^2 ≤ g v v) {v : κ → Space}
    (hv : ∀ B C, g (v B) (v C) = if B = C then 1 else 0) (u : Space) :
    ∑ B, ⟪u,v B⟫^2 ≤ Λ * ‖u‖^2 := by
  set w : Space := ∑ B, ⟪u,v B⟫ • v B with hw
  set s : ℝ := ∑ B, ⟪u,v B⟫^2 with hs
  have h₀ : 0 ≤ s := sum_nonneg fun _ _ => sq_nonneg _
  have h₁ : ⟪u,w⟫ = s := by
    rw [hw,inner_sum]
    exact sum_congr rfl fun B _ => by rw [inner_smul_right,sq]
  have h₂ : g w w = s := by
    rw [hw]
    simp only [map_sum,map_smul,_root_.sum_apply,_root_.smul_apply,hv,smul_eq_mul,mul_ite,mul_one,
      mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true]
    exact sum_congr rfl fun B _ => (sq _).symm
  have h₃ : ‖w‖^2 ≤ Λ * s := by
    have h := hg w
    rw [h₂,inv_mul_le_iff₀ hΛ] at h
    exact h
  have h₄ : s^2 ≤ (Λ * ‖u‖^2) * s := by
    have h : s ≤ ‖u‖ * ‖w‖ := h₁ ▸ real_inner_le_norm u w
    calc
      s^2 ≤ (‖u‖*‖w‖)^2 := pow_le_pow_left₀ h₀ h 2
      _ = ‖u‖^2 * ‖w‖^2 := mul_pow _ _ _
      _ ≤ ‖u‖^2 * (Λ*s) := mul_le_mul_of_nonneg_left h₃ (sq_nonneg _)
      _ = _ := by ring
  rcases h₀.eq_or_lt with h | h
  · rw [← h]
    positivity
  · exact le_of_mul_le_mul_right ((sq s).symm.trans_le h₄) h

/-- On a screen tensor of rank `r` the length for the induced metric is at most `Λ^{r/2}` times the
Euclidean square sum of the Cartesian array. -/
theorem screen_le (ht : t ∈ Set.Icc 0 S) (hΛ : 0 < Λ)
    (hg : ∀ v : Space, Λ⁻¹ * ‖v‖^2 ≤ T.slab.h t x v v) (σ : Optical.NormalData.Sign) (θ : Sphere)
    {F : (ℝ × Space) [×r]→L[ℝ] ℝ} (hF : pull ((T.phase σ).proj (t,x) θ) F = F) :
    size T.slab (t,x) F ≤ √Λ ^ r * frameLength axis F := by
  have hθ : θ ∈ (Set.univ : Set Sphere) := Set.mem_univ θ
  obtain ⟨e,he⟩ := exists_frame (T.phase σ) (p := (t,x)) ht hθ
  rw [size_screen he ht hθ hF]
  refine frameLength_le hΛ.le (fun U => ?_) F
  set u : Space := WithLp.toLp 2 fun i => U (axis i) with hu
  have hU (w : Space) : U (0,w) = ⟪u,w⟫ := by
    have h : ((0:ℝ),w) = ∑ i, w i • axis i := by
      refine Prod.ext ?_ ?_
      · rw [Prod.fst_sum]
        exact (sum_eq_zero fun i _ => mul_zero (w i)).symm
      · rw [Prod.snd_sum]
        exact ((EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr w).symm.trans
          (sum_congr rfl fun i _ => by rw [EuclideanSpace.basisFun_apply]; rfl)
    rw [h,map_sum,PiLp.inner_apply]
    refine sum_congr rfl fun i _ => ?_
    rw [map_smul,smul_eq_mul]
    rfl
  have h₀ (B) : (e B).1 = 0 :=
    ((Optical.PhaseSlab.mem_screen (T.phase σ) (p := (t,x)) ht hθ).mp (he.mem B)).1
  have h₁ (B) : e B = ((0:ℝ),(e B).2) := Prod.ext (h₀ B) rfl
  have hv (B C) : T.slab.h t x (e B).2 (e C).2 = if B = C then 1 else 0 := by
    rw [← he.ortho B C,metric_slice T.slab,h₀ B,mul_zero,zero_mul,zero_add]
    rfl
  have h₂ := bessel hΛ hg hv u
  have h₃ : ‖u‖^2 = ∑ i, U (axis i)^2 := by
    rw [EuclideanSpace.norm_sq_eq]
    exact sum_congr rfl fun i _ => sq_abs _
  rw [← h₃]
  refine (sum_congr rfl fun B _ => ?_).trans_le h₂
  rw [← hU,← h₁]

end Curvature.Strategy.Provisional.ScreenJets
