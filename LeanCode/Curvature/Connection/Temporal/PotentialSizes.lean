import Curvature.Algebra.Components
import Curvature.Connection.Temporal.ProductEntries
import Curvature.Elliptic.ScalarChart.Classical
import Curvature.Elliptic.ScalarChart.Coefficients.Frame

/-!
# Pointwise sizes in the equation of the curl potential

For `st:fd038-2:potential-array`. After integration by parts the source of the equation for one
entry of the potential is a vector field and a function which are quadratic in the connection up to
one linear term. Their time derivatives are bounded by `TA`, `A` and `A₀`.
-/

open Filter Module Set Manifold IsManifold Matrix
open scoped ContDiff Manifold Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Connection.Temporal

open Harmonic (X)
open Bel (ChartSmooth)
open Optical.NormalData (Event)
open Sobolev (axis classicalGradient)
open Elliptic.ScalarChart (densityBound densityBound_pos)

local notation "Mat₃" => Matrix (Fin 3) (Fin 3) ℝ

/-- The action of matrices on `ℝ³` as a bilinear map. -/
def applyL : Mat₃ →L[ℝ] X →L[ℝ] X := LinearMap.toContinuousLinearMap
  { toFun := fun A => euclideanOperator A
    map_add' := fun A B => by
      ext v j
      simp [euclideanOperator_apply,Matrix.add_mulVec]
    map_smul' := fun c A => by
      ext v j
      simp [euclideanOperator_apply,Matrix.smul_mulVec] }

theorem applyL_apply (A : Mat₃) (v : X) : applyL A v = euclideanOperator A v := rfl

/-- The entries of a covector on the leaf directions. -/
def gradL : (Event →L[ℝ] ℝ) →L[ℝ] X := LinearMap.toContinuousLinearMap
  { toFun := fun φ => WithLp.toLp 2 fun a => φ ((0:ℝ),axis a)
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }

theorem gradL_apply (φ : Event →L[ℝ] ℝ) (a : Fin 3) : gradL φ a = φ ((0:ℝ),axis a) := rfl

/-- The spatial gradient on the product. -/
def spaceGrad (Ω : Set Event) (u : Event → ℝ) (z : Event) : X := gradL (fderivWithin ℝ u Ω z)

section Gradient

variable {Ω : Set Event} {u : Event → ℝ} (hu : ChartSmooth Ω u)
include hu

theorem spaceGrad_smooth (hq : UniqueDiffOn ℝ Ω) : ChartSmooth Ω (spaceGrad Ω u) :=
  (hu.deriv hq).map gradL.contDiff

theorem spaceGrad_leaf {s : ℝ} (hs : ∀ y : X, (s,y) ∈ Ω) (x : X) :
    classicalGradient (fun y => u (s,y)) x = spaceGrad Ω u (s,x) := by
  ext a
  exact space_eq hu hs x (axis a)

theorem spaceGrad_dot (hq : UniqueDiffOn ℝ Ω) {z : Event} (hz : z ∈ Ω)
    (hc : z ∈ closure (interior Ω)) :
    dot Ω (spaceGrad Ω u) z = spaceGrad Ω (dot Ω u) z := by
  have h := (gradL.hasFDerivAt.comp_hasFDerivWithinAt z ((hu.deriv hq).has hz)).fderivWithin
    (hq z hz)
  refine (DFunLike.congr_fun h ((1:ℝ),(0:X))).trans ?_
  ext a
  refine Eq.trans ?_ (mixed_deriv hu hq hz hc ((0:ℝ),axis a) ((1:ℝ),(0:X)))
  have h' := ((hu.deriv hq).has hz).clm_apply (hasFDerivWithinAt_const ((0:ℝ),(axis a : X)) z Ω)
  rw [h'.fderivWithin (hq z hz)]
  simp [gradL_apply]

theorem spaceGrad_pair (z : Event) (w : X) (hz : z ∈ Ω) :
    fderivWithin ℝ u Ω z ((0:ℝ),w) = inner ℝ (spaceGrad Ω u z) w := by
  have _ := hu.has hz
  have he : ((0:ℝ),w) = ∑ a, w a • ((0:ℝ),(axis a : X)) := by
    refine Prod.ext ?_ ?_
    · simp [Prod.fst_sum]
    · rw [Prod.snd_sum]
      ext c
      simp [axis,Pi.single_apply]
  rw [he,map_sum,PiLp.inner_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_smul,smul_eq_mul]
  rfl

end Gradient

theorem epsilon_abs (i j l : Fin 3) : |WeylArray.epsilon i j l| ≤ 1 := by
  unfold WeylArray.epsilon
  split_ifs <;> simp

namespace ProductChart

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M} {t : M → ℝ}
  {C : Setting I g t} {Ω : Set Event} (P : ProductChart C Ω)

/-- The leaf metric is a scalar chart metric. -/
abbrev LeafMetric (s : ℝ) : Prop := Elliptic.ScalarChart.Metric fun x : X => P.gram (s,x)

section Leaf

variable {s : ℝ} (hg : P.LeafMetric s) {x : X} (hz : (s,x) ∈ Ω)
include hg

theorem ρ_le : P.ρ (s,x) ≤ densityBound := (hg.bounds_q x).2.1

include hz in
theorem frame_norm (j : Fin 3) : ‖P.frame j (s,x)‖ ≤ √2 := by
  have h := (hg.frame_bounds (P.columns_ortho hz) (axis j)).1.2
  have he : euclideanOperator (P.columns (s,x)) (axis j) = P.frame j (s,x) := by
    ext a
    simp [euclideanOperator_apply,columns,axis]
  rwa [he,show ‖(axis j : X)‖ = 1 by simp [axis],mul_one] at h

end Leaf

/-- Pointwise bounds of the spatial entries, the temporal entries and the time derivative of the
spatial entries. -/
structure Sizes (z : Event) (a a₀ τ : ℝ) : Prop where
  space : ∀ (l : Fin 3) (α β : Fin 4), |P.entry l.succ α β z| ≤ a
  time : ∀ α β : Fin 4, |P.entry 0 α β z| ≤ a₀
  rate : ∀ (l : Fin 3) (α β : Fin 4), |dot Ω (P.entry l.succ α β) z| ≤ τ

/-- The vector field in the source for the entry `(i,α,β)`. -/
def sourceField (i : Fin 3) (α β : Fin 4) (z : Event) : X :=
  ∑ jl : Fin 3 × Fin 3, (WeylArray.epsilon i jl.1 jl.2 * P.entry jl.2.succ α β z) •
    (P.ρ z • P.frame jl.1 z)

/-- The function in the source for the entry `(i,α,β)`. -/
def sourceScalar (i : Fin 3) (α β : Fin 4) (z : Event) : ℝ :=
  -∑ jl : Fin 3 × Fin 3, (WeylArray.epsilon i jl.1 jl.2 * P.entry jl.2.succ α β z) *
    (P.ρ z * P.frameDiv jl.1 z)

theorem sourceField_smooth (i : Fin 3) (α β : Fin 4) : ChartSmooth Ω (P.sourceField i α β) :=
  ChartSmooth.sum _ fun jl _ => ((ChartSmooth.const _).mul (P.entry_smooth jl.2.succ α β)).smul
    (P.ρ_smooth.smul (P.smooth_frame jl.1))

theorem sourceScalar_smooth (i : Fin 3) (α β : Fin 4) : ChartSmooth Ω (P.sourceScalar i α β) :=
  (ChartSmooth.sum _ fun jl _ => ((ChartSmooth.const _).mul (P.entry_smooth jl.2.succ α β)).mul
    (P.ρ_smooth.mul (P.frameDiv_smooth jl.1))).neg

section Sizes

variable {s a a₀ τ : ℝ} (hg : P.LeafMetric s) {x : X} {p : M} (hp : P.map p = (s,x))
  (hl : P.n (s,x) ≤ 1) (hS : P.Sizes (s,x) a a₀ τ)
include hS

theorem Sizes.nonneg : 0 ≤ a ∧ 0 ≤ a₀ ∧ 0 ≤ τ :=
  ⟨(abs_nonneg _).trans (hS.space 0 0 0),(abs_nonneg _).trans (hS.time 0 0),
    (abs_nonneg _).trans (hS.rate 0 0 0)⟩

theorem frameDiv_le (j : Fin 3) : |P.frameDiv j (s,x)| ≤ 3 * a := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ a fun m _ =>
    hS.space m m.succ j.succ).trans_eq ?_)
  simp

include hp in
theorem frameDiv_dot (j : Fin 3) : |dot Ω (P.frameDiv j) (s,x)| ≤ 3 * τ := by
  have hz : (s,x) ∈ Ω := hp ▸ P.mem p
  have h : HasFDerivWithinAt (P.frameDiv j)
      (∑ m : Fin 3, fderivWithin ℝ (P.entry m.succ m.succ j.succ) Ω (s,x)) Ω (s,x) :=
    HasFDerivWithinAt.fun_sum fun m _ => (P.entry_smooth m.succ m.succ j.succ).has hz
  rw [dot,h.fderivWithin (P.unique _ hz),_root_.sum_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ τ fun m _ =>
    hS.rate m m.succ j.succ).trans_eq ?_)
  simp

include hp hg hl

theorem frame_dot_le (j : Fin 3) : ‖dot Ω (P.frame j) (s,x)‖ ≤ 5 * (a + a₀) := by
  have hz : (s,x) ∈ Ω := hp ▸ P.mem p
  obtain ⟨ha,ha₀,_⟩ := hS.nonneg
  have h := P.frame_dot p j
  rw [hp] at h
  rw [h]
  have hn := P.n_pos hz
  have hb (m : Fin 3) : ‖(P.n (s,x) * (P.entry 0 m.succ j.succ (s,x) +
      P.entry j.succ 0 m.succ (s,x))) • P.frame m (s,x)‖ ≤ (a + a₀) * √2 := by
    rw [norm_smul,Real.norm_eq_abs,abs_mul,abs_of_pos hn]
    refine mul_le_mul ?_ (P.frame_norm hg hz m) (norm_nonneg _) (by positivity)
    refine (mul_le_of_le_one_left (abs_nonneg _) hl).trans ((abs_add_le _ _).trans ?_)
    linarith [hS.time m.succ j.succ,hS.space j 0 m.succ]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun m _ => hb m).trans ?_)
  have h₂ : √2 ≤ 5/3 := Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
  simp only [Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
  nlinarith [mul_le_mul_of_nonneg_left h₂ (add_nonneg ha ha₀)]

/-- The size of `(∂ₜ q) v`. -/
theorem flux_dot_le (v : X) :
    ‖applyL (dot Ω P.flux (s,x)) v‖ ≤ 12 * densityBound * (a * ‖v‖) := by
  have hz : (s,x) ∈ Ω := hp ▸ P.mem p
  obtain ⟨ha,ha₀,_⟩ := hS.nonneg
  have hn := P.n_pos hz
  have hρ := P.ρ_pos hz
  have hd := P.flux_dot p
  rw [hp] at hd
  set K : Mat₃ := Matrix.of fun i j => P.entry (Fin.succ i) 0 (Fin.succ j) (s,x)
  have hF := hg.frame_bounds (P.columns_ortho hz)
  have hK (w : X) : ‖euclideanOperator K w‖ ≤ 3 * a * ‖w‖ := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [EuclideanSpace.real_norm_sq_eq]
    have hr (i : Fin 3) : (euclideanOperator K w i) ^ 2 ≤ 3 * a ^ 2 * ‖w‖ ^ 2 := by
      change (∑ j, K i j * w j) ^ 2 ≤ _
      refine (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_
      rw [EuclideanSpace.real_norm_sq_eq]
      refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      refine (Finset.sum_le_card_nsmul _ _ (a ^ 2) fun j _ => ?_).trans_eq (by simp)
      exact sq_le_sq' (abs_le.mp (hS.space i 0 j.succ)).1 (abs_le.mp (hS.space i 0 j.succ)).2
    refine (Finset.sum_le_card_nsmul _ _ _ fun i _ => hr i).trans_eq ?_
    simp only [Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
    ring
  have h₂ : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hv : ‖euclideanOperator (P.columns (s,x) * K * (P.columns (s,x))ᵀ) v‖ ≤ 6 * a * ‖v‖ := by
    rw [Matrix.mul_assoc,euclideanOperator_mul,euclideanOperator_mul]
    refine ((hF _).1.2.trans (mul_le_mul_of_nonneg_left ((hK _).trans
      (mul_le_mul_of_nonneg_left (hF v).2.2 (by positivity))) (Real.sqrt_nonneg _))).trans_eq ?_
    calc √2 * (3 * a * (√2 * ‖v‖)) = (√2 * √2) * (3 * a * ‖v‖) := by ring
      _ = 6 * a * ‖v‖ := by rw [h₂]; ring
  rw [hd,map_smul,_root_.smul_apply,norm_smul,applyL_apply,
    Real.norm_of_nonneg (by positivity)]
  have hc : 2 * P.ρ (s,x) * P.n (s,x) ≤ 2 * densityBound := by
    have := mul_le_mul (P.ρ_le hg (x := x)) hl hn.le densityBound_pos.le
    linarith
  refine (mul_le_mul hc hv (norm_nonneg _) (by linarith [densityBound_pos])).trans_eq ?_
  ring

omit hp hl in
theorem sourceField_le (hz : (s,x) ∈ Ω) (i : Fin 3) (α β : Fin 4) :
    ‖P.sourceField i α β (s,x)‖ ≤ 18 * densityBound * a := by
  obtain ⟨ha,_,_⟩ := hS.nonneg
  have hD := densityBound_pos
  have h₂ : √2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
  have hb (jl : Fin 3 × Fin 3) : ‖(WeylArray.epsilon i jl.1 jl.2 * P.entry jl.2.succ α β (s,x)) •
      (P.ρ (s,x) • P.frame jl.1 (s,x))‖ ≤ 2 * densityBound * a := by
    rw [norm_smul,norm_smul,Real.norm_eq_abs,abs_mul,Real.norm_of_nonneg (P.ρ_pos hz).le]
    have h₁ : |WeylArray.epsilon i jl.1 jl.2| * |P.entry jl.2.succ α β (s,x)| ≤ a :=
      (mul_le_of_le_one_left (abs_nonneg _) (epsilon_abs _ _ _)).trans (hS.space _ _ _)
    have h₃ : P.ρ (s,x) * ‖P.frame jl.1 (s,x)‖ ≤ densityBound * 2 :=
      mul_le_mul (P.ρ_le hg) ((P.frame_norm hg hz _).trans h₂) (norm_nonneg _) hD.le
    refine (mul_le_mul h₁ h₃ (by have := P.ρ_pos hz; positivity) ha).trans_eq (by ring)
  refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun jl _ => hb jl).trans_eq ?_)
  simp only [Finset.card_univ,Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul]
  push_cast
  ring

omit hp hl in
theorem sourceScalar_le (hz : (s,x) ∈ Ω) (i : Fin 3) (α β : Fin 4) :
    |P.sourceScalar i α β (s,x)| ≤ 27 * densityBound * (a * a) := by
  obtain ⟨ha,_,_⟩ := hS.nonneg
  have hD := densityBound_pos
  have hb (jl : Fin 3 × Fin 3) : |(WeylArray.epsilon i jl.1 jl.2 * P.entry jl.2.succ α β (s,x)) *
      (P.ρ (s,x) * P.frameDiv jl.1 (s,x))| ≤ 3 * densityBound * (a * a) := by
    rw [abs_mul,abs_mul,abs_mul,abs_of_pos (P.ρ_pos hz)]
    have h₁ : |WeylArray.epsilon i jl.1 jl.2| * |P.entry jl.2.succ α β (s,x)| ≤ a :=
      (mul_le_of_le_one_left (abs_nonneg _) (epsilon_abs _ _ _)).trans (hS.space _ _ _)
    have h₃ : P.ρ (s,x) * |P.frameDiv jl.1 (s,x)| ≤ densityBound * (3 * a) :=
      mul_le_mul (P.ρ_le hg) (P.frameDiv_le hS _) (abs_nonneg _) hD.le
    refine (mul_le_mul h₁ h₃ (by have := P.ρ_pos hz; positivity) ha).trans_eq (by ring)
  rw [sourceScalar,abs_neg]
  refine (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_card_nsmul _ _ _ fun jl _ => hb jl).trans_eq ?_)
  simp only [Finset.card_univ,Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul]
  push_cast
  ring

theorem sourceField_dot_le (i : Fin 3) (α β : Fin 4) :
    ‖dot Ω (P.sourceField i α β) (s,x)‖ ≤ 45 * densityBound * (τ + a * a + a * a₀) := by
  have hz : (s,x) ∈ Ω := hp ▸ P.mem p
  obtain ⟨ha,ha₀,hτ⟩ := hS.nonneg
  have hD := densityBound_pos
  have h₂ : √2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
  have hρ : dot Ω P.ρ (s,x) = 0 := by rw [← hp]; exact P.ρ_time p
  have hd (jl : Fin 3 × Fin 3) := (((hasFDerivWithinAt_const (WeylArray.epsilon i jl.1 jl.2)
    (s,x) Ω).fun_mul ((P.entry_smooth jl.2.succ α β).has hz))).fun_smul
      ((P.ρ_smooth.has hz).fun_smul ((P.smooth_frame jl.1).has hz))
  have he : dot Ω (P.sourceField i α β) (s,x) = ∑ jl : Fin 3 × Fin 3,
      ((WeylArray.epsilon i jl.1 jl.2 * P.entry jl.2.succ α β (s,x)) •
        (P.ρ (s,x) • dot Ω (P.frame jl.1) (s,x)) +
      (WeylArray.epsilon i jl.1 jl.2 * dot Ω (P.entry jl.2.succ α β) (s,x)) •
        (P.ρ (s,x) • P.frame jl.1 (s,x))) := by
    have h := HasFDerivWithinAt.fun_sum (u := Finset.univ) fun jl _ => hd jl
    refine (DFunLike.congr_fun (h.fderivWithin (P.unique _ hz)) ((1:ℝ),(0:X))).trans ?_
    rw [_root_.sum_apply]
    refine Finset.sum_congr rfl fun jl _ => ?_
    have hρ' : fderivWithin ℝ P.ρ Ω (s,x) ((1:ℝ),(0:X)) = 0 := hρ
    simp only [_root_.add_apply,_root_.smul_apply,ContinuousLinearMap.smulRight_apply,hρ',
      zero_smul,add_zero,smul_zero,smul_eq_mul]
    rfl
  have hb (jl : Fin 3 × Fin 3) : ‖(WeylArray.epsilon i jl.1 jl.2 * P.entry jl.2.succ α β (s,x)) •
        (P.ρ (s,x) • dot Ω (P.frame jl.1) (s,x)) +
      (WeylArray.epsilon i jl.1 jl.2 * dot Ω (P.entry jl.2.succ α β) (s,x)) •
        (P.ρ (s,x) • P.frame jl.1 (s,x))‖ ≤ 5 * densityBound * (τ + a * a + a * a₀) := by
    refine (norm_add_le _ _).trans ?_
    simp only [norm_smul,Real.norm_eq_abs,abs_mul,abs_of_pos (P.ρ_pos hz)]
    have h₁ : |WeylArray.epsilon i jl.1 jl.2| * |P.entry jl.2.succ α β (s,x)| ≤ a :=
      (mul_le_of_le_one_left (abs_nonneg _) (epsilon_abs _ _ _)).trans (hS.space _ _ _)
    have h₁' : |WeylArray.epsilon i jl.1 jl.2| * |dot Ω (P.entry jl.2.succ α β) (s,x)| ≤ τ :=
      (mul_le_of_le_one_left (abs_nonneg _) (epsilon_abs _ _ _)).trans (hS.rate _ _ _)
    have h₃ : P.ρ (s,x) * ‖P.frame jl.1 (s,x)‖ ≤ densityBound * 2 :=
      mul_le_mul (P.ρ_le hg) ((P.frame_norm hg hz _).trans h₂) (norm_nonneg _) hD.le
    have h₄ : P.ρ (s,x) * ‖dot Ω (P.frame jl.1) (s,x)‖ ≤ densityBound * (5 * (a + a₀)) :=
      mul_le_mul (P.ρ_le hg) (P.frame_dot_le hg hp hl hS _) (norm_nonneg _) hD.le
    have h₅ := mul_le_mul h₁ h₄ (by have := P.ρ_pos hz; positivity) ha
    have h₆ := mul_le_mul h₁' h₃ (by have := P.ρ_pos hz; positivity) hτ
    nlinarith [h₅,h₆,mul_nonneg hD.le hτ]
  rw [he]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun jl _ => hb jl).trans_eq ?_)
  simp only [Finset.card_univ,Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul]
  push_cast
  ring

omit hl in
theorem sourceScalar_dot_le (i : Fin 3) (α β : Fin 4) :
    |dot Ω (P.sourceScalar i α β) (s,x)| ≤ 54 * densityBound * (τ * a) := by
  have hz : (s,x) ∈ Ω := hp ▸ P.mem p
  obtain ⟨ha,ha₀,hτ⟩ := hS.nonneg
  have hD := densityBound_pos
  have hρ : fderivWithin ℝ P.ρ Ω (s,x) ((1:ℝ),(0:X)) = 0 := by rw [← hp]; exact P.ρ_time p
  have hd (jl : Fin 3 × Fin 3) := (((hasFDerivWithinAt_const (WeylArray.epsilon i jl.1 jl.2)
    (s,x) Ω).fun_mul ((P.entry_smooth jl.2.succ α β).has hz))).fun_mul
      ((P.ρ_smooth.has hz).fun_mul ((P.frameDiv_smooth jl.1).has hz))
  have he : dot Ω (P.sourceScalar i α β) (s,x) = -∑ jl : Fin 3 × Fin 3,
      ((WeylArray.epsilon i jl.1 jl.2 * P.entry jl.2.succ α β (s,x)) *
        (P.ρ (s,x) * dot Ω (P.frameDiv jl.1) (s,x)) +
      (WeylArray.epsilon i jl.1 jl.2 * dot Ω (P.entry jl.2.succ α β) (s,x)) *
        (P.ρ (s,x) * P.frameDiv jl.1 (s,x))) := by
    have h := (HasFDerivWithinAt.fun_sum (u := Finset.univ) fun jl _ => hd jl).fun_neg
    refine (DFunLike.congr_fun (h.fderivWithin (P.unique _ hz)) ((1:ℝ),(0:X))).trans ?_
    rw [_root_.neg_apply,_root_.sum_apply]
    refine congrArg Neg.neg (Finset.sum_congr rfl fun jl _ => ?_)
    simp only [_root_.add_apply,_root_.smul_apply,hρ,smul_zero,add_zero,smul_eq_mul]
    rw [dot,dot]
    ring
  have hb (jl : Fin 3 × Fin 3) : |(WeylArray.epsilon i jl.1 jl.2 * P.entry jl.2.succ α β (s,x)) *
        (P.ρ (s,x) * dot Ω (P.frameDiv jl.1) (s,x)) +
      (WeylArray.epsilon i jl.1 jl.2 * dot Ω (P.entry jl.2.succ α β) (s,x)) *
        (P.ρ (s,x) * P.frameDiv jl.1 (s,x))| ≤ 6 * densityBound * (τ * a) := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,abs_mul,abs_mul,abs_mul,abs_mul,abs_of_pos (P.ρ_pos hz)]
    have h₁ : |WeylArray.epsilon i jl.1 jl.2| * |P.entry jl.2.succ α β (s,x)| ≤ a :=
      (mul_le_of_le_one_left (abs_nonneg _) (epsilon_abs _ _ _)).trans (hS.space _ _ _)
    have h₁' : |WeylArray.epsilon i jl.1 jl.2| * |dot Ω (P.entry jl.2.succ α β) (s,x)| ≤ τ :=
      (mul_le_of_le_one_left (abs_nonneg _) (epsilon_abs _ _ _)).trans (hS.rate _ _ _)
    have h₃ : P.ρ (s,x) * |P.frameDiv jl.1 (s,x)| ≤ densityBound * (3 * a) :=
      mul_le_mul (P.ρ_le hg) (P.frameDiv_le hS _) (abs_nonneg _) hD.le
    have h₄ : P.ρ (s,x) * |dot Ω (P.frameDiv jl.1) (s,x)| ≤ densityBound * (3 * τ) :=
      mul_le_mul (P.ρ_le hg) (P.frameDiv_dot hp hS _) (abs_nonneg _) hD.le
    have h₅ := mul_le_mul h₁ h₄ (by have := P.ρ_pos hz; positivity) ha
    have h₆ := mul_le_mul h₁' h₃ (by have := P.ρ_pos hz; positivity) hτ
    nlinarith [h₅,h₆]
  rw [he,abs_neg]
  refine (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_card_nsmul _ _ _ fun jl _ => hb jl).trans_eq ?_)
  simp only [Finset.card_univ,Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul]
  push_cast
  ring

end Sizes

end ProductChart

end Curvature.Connection.Temporal
