import Curvature.Coulomb.Data.LeafSplitting
import Curvature.Coulomb.Window.MatrixEquation

/-!
# Construction of the Fermi frame

Lemma `st:fd042-1:fermi-frame`. The coefficient matrix M of a spatial frame satisfies the Fermi
equation exactly when `Ṁ = (n g⁻¹ k) M`. For buffer data this coefficient is a smooth path in every
`Hʳ`, so there is exactly one solution with the given initial frame, `M - M(s)` is a smooth path in
every `Hʳ`, and the pairings of the frame vectors are constant in time.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ENNReal ContDiff Manifold Topology Matrix.Norms.Frobenius
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Coulomb

open Harmonic (X)
open Optical
open Optical.NormalData (Event)
open Optical.NormalizedPhase.Interval
open Optical.NormalizedPhase.Product (cutClock)
open Connection.Buffer (Cb H)
open Sobolev (axis classicalGradient Gradient)
open Window

local notation "I" => 𝓘(ℝ, X)

attribute [local instance] Time.Domain.charts Time.Domain.manifold

local notation "A" => Optical.NormalizedPhase.Interval.model

section Columns

/-- The coefficient matrix of three vectors, one vector in each column. -/
def frameArray (E : Fin 3 → X) : Mat₃ := Matrix.of fun i a => E a i

/-- The vector in one column. -/
def column (a : Fin 3) : Mat₃ →ₗ[ℝ] X where
  toFun M := WithLp.toLp 2 fun i => M i a
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem column_apply (a : Fin 3) (M : Mat₃) (i : Fin 3) : column a M i = M i a := rfl

@[simp] theorem column_frame (E : Fin 3 → X) (a : Fin 3) : column a (frameArray E) = E a := rfl

theorem column_mul (L : X →L[ℝ] X) (M : Mat₃) (a : Fin 3) :
    column a (endomorphismArray L * M) = L (column a M) := by
  have h : L (column a M) = ∑ j, M j a • L (axis j) := by
    have h := congrArg L (sum_axis (column a M))
    simp only [map_sum,map_smul] at h
    exact h.symm
  refine PiLp.ext fun i => ?_
  rw [h,WithLp.ofLp_sum,Finset.sum_apply]
  change ∑ j, L (axis j) i * M j a = ∑ j, M j a * L (axis j) i
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

/-- The coefficient matrix as a linear function of the vectors. -/
def frameLinear : (Fin 3 → X) →ₗ[ℝ] Mat₃ where
  toFun := frameArray
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

section Linear

variable {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (L : F →ₗ[ℝ] G)

theorem linear_hasDeriv {V : ℝ → F} {V' : F} {J : Set ℝ} {t : ℝ}
    (h : HasDerivWithinAt V V' J t) : HasDerivWithinAt (fun u => L (V u)) (L V') J t :=
  L.toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt t h

theorem linear_contDiff {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {n : ℕ∞ω} {V : Y → F}
    (h : ContDiff ℝ n V) : ContDiff ℝ n fun y => L (V y) :=
  L.toContinuousLinearMap.contDiff.comp h

theorem linear_bounded {a b : ℝ} {k : ℕ∞} {r : ℕ} {f : ℝ → X → F} (h : BoundedPath a b k r f) :
    BoundedPath a b k r fun t x => L (f t x) := h.linear L.toContinuousLinearMap

end Linear
end Columns

namespace Leaf

variable {J : Time.Domain} (P : SlabMetric J)

/-- The field on the product with the spatial coefficients `V(t,x)`. -/
def lift (V : Event → X) (q : J × X) : TangentSpace A q := (dι q).inverse (0,V (incl q))

theorem dι_lift (V : Event → X) (q : J × X) : dι q (lift V q) = (0,V (incl q)) :=
  (incl_invertible q).self_apply_inverse _

theorem lift_slice (V : Event → X) (r : J) (x : X) :
    lift V (slice r x) = push r x (V (r.val,x)) :=
  (incl_invertible (slice r x)).injective ((dι_lift V _).trans (dι_push r x _).symm)

theorem lift_smooth {V : Event → X} (hV : Slab.Smooth J.carrier V) :
    SmoothField A (lift (J := J) V) := SlabMetric.smooth_field (spatial_slab hV) (dι_lift V)

/-- The coordinate matrix `n g⁻¹ k`. -/
def coefficient (t : ℝ) (x : X) : Mat₃ := P.n (t,x) • ((array P t x)⁻¹ * secondArray P t x)

theorem coefficient_eq (r : J) (x : X) : coefficient P r.val x = endomorphismArray (B P r x) :=
  (B_matrix P r x).symm

/-- The Fermi equation `D_T Y = 𝐠(D_T T,Y)T` for a field on the product. -/
def Fermi (Y : ∀ q : J × X, TangentSpace A q) : Prop := ∀ q,
  P.lorentzian.toSmoothMetric.vectorDerivative Y q (T P q) =
    P.field q (shape P q (T P q)) (Y q) • T P q

/-- The Fermi equation for a smooth spatial field is `V̇ = BV`. -/
theorem fermi_lift {V : Event → X} (hV : Slab.Smooth J.carrier V) : Fermi P (lift V) ↔
    ∀ (r : J) (x : X), derivWithin (fun s : ℝ => V (s,x)) J.carrier r.val =
      B P r x (V (r.val,x)) := by
  have h (r : J) (x : X) := fermi_iff P r x hV (dι_lift V)
  constructor
  · intro hf r x
    refine (h r x).mp ((hf (slice r x)).trans ?_)
    rw [acceleration_pair P r x (dι_lift V)]
  · rintro hd ⟨r,x⟩
    refine ((h r x).mpr (hd r x)).trans ?_
    rw [← acceleration_pair P r x (dι_lift V)]
    rfl

/-- The time derivative of the pairing of two solutions of `V̇ = BV` vanishes. -/
theorem pairing_time (r : J) (x : X) {V W : ℝ → X}
    (hV : HasDerivWithinAt V (B P r x (V r.val)) J.carrier r.val)
    (hW : HasDerivWithinAt W (B P r x (W r.val)) J.carrier r.val) :
    HasDerivWithinAt (fun s : ℝ => P.h (s,x) (V s) (W s)) 0 J.carrier r.val := by
  refine (((metric_time P r x).clm_apply hV).clm_apply hW).congr_deriv ?_
  have h₁ := B_pair P r x (V r.val) (W r.val)
  have h₂ := B_pair P r x (W r.val) (V r.val)
  rw [P.h_symm (slab_mem P r x)] at h₂
  have h₃ := second_symm P r x (W r.val) (V r.val)
  change -(2 * P.n (r.val,x)) * second P r x (V r.val) (W r.val) +
    P.h (r.val,x) (B P r x (V r.val)) (W r.val) + P.h (r.val,x) (V r.val) (B P r x (W r.val)) = 0
  rw [h₁,h₂,h₃]
  ring

end Leaf

/-- The coefficient matrix of an initial frame with bounded coefficients and `D_x E₀` in every
`Hʳ` is in every `C_b^r`. -/
theorem initial_bounded {M : X → Mat₃} (hM : ContDiff ℝ ∞ M) (hb : ∃ C, ∀ x, ‖M x‖ ≤ C)
    (hD : ∀ r, ∃ u : H r (Gradient 3 Mat₃), H.value r u =ᵐ[volume] classicalGradient M) (r : ℕ) :
    ∃ u : Cb r Mat₃, Cb.field u = M := by
  have h : BoundedPath (0:ℝ) 0 ⊤ r fun _ => M := by
    refine bounded_slices le_rfl (fun _ _ => hM) (boundedPath_singleton.mpr
      ⟨hM.of_le (by simp),fun α => ?_⟩) (fun q => sobolevPath_singleton.mpr (hD q)) r
    have hα : α.val = 0 := by
      have h := Weighted.mem_indices.mp α.property
      exact Weighted.degree_eq_zero.mp (Nat.le_zero.mp h)
    obtain ⟨C,hC⟩ := hb
    exact ⟨C,fun x => by rw [hα,Mixed.derivs_zero]; exact hC x⟩
  obtain ⟨F,-,hF⟩ := h
  exact ⟨F 0,hF 0 (left_mem_Icc.mpr le_rfl)⟩

namespace BufferData

variable {s b c l C_S H t : ℝ} (B : BufferData s b c l C_S H)

theorem secondArray_continuous (ht : t ∈ Icc s b) :
    ContDiff ℝ ∞ (Leaf.secondArray B.space t) := by
  have h := components₂_smooth (Leaf.k_smooth B.space (B.time ht))
  rwa [← Leaf.secondArray_eq] at h

/-- The matrix `n g⁻¹ k` is a smooth path in every `Hʳ`. -/
theorem coefficient_path (r : ℕ) : SobolevPath s b ⊤ r (Leaf.coefficient B.space) :=
  SobolevPath.apply₂ (ContinuousLinearMap.lsmul ℝ ℝ) (B.bounded_lapse r)
    (SobolevPath.apply₂ product (B.bounded_inverse r) (B.second_path r))

theorem coefficient_continuous (ht : t ∈ Icc s b) : Continuous (Leaf.coefficient B.space t) :=
  (((B.bounded_lapse 0).contDiff ht).continuous).smul
    ((((B.bounded_inverse 0).contDiff ht).continuous).mul (B.secondArray_continuous ht).continuous)

/-- A smooth spatial frame over `[s,b]` with initial value `E₀` at the time s which satisfies the
Fermi equation if `s < b`. -/
structure IsFermi (E₀ : Fin 3 → X → X) (E : Fin 3 → Event → X) : Prop where
  smooth : ∀ i, FamilySmooth s b (E i)
  initial : ∀ i x, E i (s,x) = E₀ i x
  fermi : s < b → ∀ i, Leaf.Fermi B.space (Leaf.lift (E i))

variable {B} {E₀ : Fin 3 → X → X} {E : Fin 3 → Event → X}

theorem full_smooth {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : Event → F}
    (hs : s < b) (hf : FamilySmooth s b f) : Slab.Smooth B.J.carrier f := by
  rw [B.full hs]
  exact (familySmooth_iff hs).mp hf

/-- The equation `V̇ = BV` for the frame vectors. -/
theorem IsFermi.derivative (h : IsFermi B E₀ E) (hs : s < b) (ht : t ∈ Icc s b) (i : Fin 3)
    (x : X) : HasDerivWithinAt (fun u => E i (u,x))
      (Leaf.B B.space (B.time ht) x (E i (t,x))) B.J.carrier t := by
  have hd := (Leaf.fermi_lift B.space (full_smooth hs (h.smooth i))).mp (h.fermi hs i) (B.time ht) x
  have hE := SlabMetric.time_derivative (full_smooth (B := B) hs (h.smooth i))
    (Leaf.slab_mem B.space (B.time ht) x)
  refine hE.congr_deriv (Eq.trans ?_ hd)
  exact (Leaf.time_deriv B.space (B.time ht) x (full_smooth hs (h.smooth i))).symm

/-- The matrix equation `Ṁ = (n g⁻¹ k)M`. -/
theorem IsFermi.matrix (h : IsFermi B E₀ E) (hs : s < b) (ht : t ∈ Icc s b) (x : X) :
    HasDerivWithinAt (fun u => frameArray fun i => E i (u,x))
      (Leaf.coefficient B.space t x * frameArray fun i => E i (t,x)) (Icc s b) t := by
  have hp : HasDerivWithinAt (fun u i => E i (u,x))
      (fun i => Leaf.B B.space (B.time ht) x (E i (t,x))) (Icc s b) t :=
    hasDerivWithinAt_pi.mpr fun i => (h.derivative hs ht i x).mono B.subset
  refine (linear_hasDeriv frameLinear hp).congr_deriv ?_
  have hc : Leaf.coefficient B.space t x = _ := Leaf.coefficient_eq B.space (B.time ht) x
  rw [hc]
  ext i a
  exact congrArg (fun v : X => v i) (column_mul (Leaf.B B.space (B.time ht) x)
    (frameArray fun i => E i (t,x)) a).symm

/-- Two Fermi frames with the same initial value agree. -/
theorem IsFermi.unique {E' : Fin 3 → Event → X} (h : IsFermi B E₀ E) (h' : IsFermi B E₀ E')
    (i : Fin 3) (ht : t ∈ Icc s b) (x : X) : E' i (t,x) = E i (t,x) := by
  rcases B.le.eq_or_lt with hs | hs
  · obtain rfl : t = s := le_antisymm (hs ▸ ht.2) ht.1
    rw [h.initial,h'.initial]
  · have hc : ContinuousOn (fun u => Leaf.coefficient B.space u x) (Icc s b) :=
      (((B.coefficient_path (0+2)).bounded fun _ hu => B.coefficient_continuous hu).at_point
        hs x).continuousOn
    have hd {F : Fin 3 → Event → X} (hF : IsFermi B E₀ F) (u : ℝ) (hu : u ∈ Icc s b) :=
      (hF.matrix hs hu x).congr_deriv (add_zero _).symm
    have he := matrix_unique (G := fun _ => 0) hs hc continuousOn_const
      (M := fun u => frameArray fun i => E' i (u,x)) (N := fun u => frameArray fun i => E i (u,x))
      (congrArg frameArray (funext fun i => (h'.initial i x).trans (h.initial i x).symm))
      (hd h') (hd h) ht
    exact congrArg (column i) he

/-- The frame stays orthonormal. -/
theorem IsFermi.frame (h : IsFermi B E₀ E)
    (h₀ : Frame (Leaf.metric B.space (B.time (left_mem_Icc.mpr B.le))) E₀) (ht : t ∈ Icc s b) :
    Frame (Leaf.metric B.space (B.time ht)) fun i x => E i (t,x) where
  smooth i := (contMDiffOn_vectorSpace_iff_contDiffOn (V := fun x : X => E i (t,x))).mpr
    ((h.smooth i).slice B.le ht).contDiffOn
  orthonormal x i j := by
    have hi : B.space.h (s,x) (E i (s,x)) (E j (s,x)) = if i = j then 1 else 0 := by
      rw [h.initial,h.initial]
      exact h₀.orthonormal x i j
    rcases B.le.eq_or_lt with hs | hs
    · obtain rfl : t = s := le_antisymm (hs ▸ ht.2) ht.1
      exact hi
    · have hd (u : ℝ) (hu : u ∈ Icc s b) := (Leaf.pairing_time B.space (B.time hu) x
        (h.derivative hs hu i x) (h.derivative hs hu j x)).mono B.subset
      refine Eq.trans (constant_of_has_deriv_right_zero
        (f := fun u => B.space.h (u,x) (E i (u,x)) (E j (u,x)))
        (fun u hu => (hd u hu).continuousWithinAt)
        (fun u hu => (hd u (Ico_subset_Icc_self hu)).mono_of_mem_nhdsWithin
          (Icc_mem_nhdsGE_of_mem hu)) t ht) hi

/-- **Lemma** `st:fd042-1:fermi-frame`. For a smooth orthonormal frame `E₀` of the first leaf with
bounded coefficients and `D_x E₀ ∈ Hʳ` for all r there is exactly one smooth spatial frame with
initial value `E₀` which satisfies the Fermi equation if `s < b`. It is orthonormal, its
coefficients are smooth paths in every `C_b^r`, and their gradient is one in every `Hʳ`. -/
theorem fermi_frame (B : BufferData s b c l C_S H) {E₀ : Fin 3 → X → X}
    (h₀ : Frame (Leaf.metric B.space (B.time (left_mem_Icc.mpr B.le))) E₀)
    (hb : ∃ C, ∀ x, ‖frameArray fun i => E₀ i x‖ ≤ C)
    (hD : ∀ r, ∃ u : Connection.Buffer.H r (Gradient 3 Mat₃), Connection.Buffer.H.value r u
      =ᵐ[volume] classicalGradient fun x => frameArray fun i => E₀ i x) :
    ∃ E : Fin 3 → Event → X, IsFermi B E₀ E ∧
      (∀ E', IsFermi B E₀ E' → ∀ i, ∀ t ∈ Icc s b, ∀ x, E' i (t,x) = E i (t,x)) ∧
      (∀ t (ht : t ∈ Icc s b), Frame (Leaf.metric B.space (B.time ht)) fun i x => E i (t,x)) ∧
      ∀ r, (BoundedPath s b ⊤ r fun t x => frameArray fun i => E i (t,x)) ∧
        SobolevPath s b ⊤ r fun t => classicalGradient fun x => frameArray fun i => E i (t,x) := by
  have hE₀ (i : Fin 3) : ContDiff ℝ ∞ (E₀ i) := contDiffOn_univ.mp
    ((contMDiffOn_vectorSpace_iff_contDiffOn (V := fun x : X => E₀ i x)).mp (h₀.smooth i))
  let M₀ : X → Mat₃ := fun x => frameArray fun i => E₀ i x
  have hM₀ : ContDiff ℝ ∞ M₀ := linear_contDiff frameLinear (contDiff_pi.mpr hE₀)
  have hc := initial_bounded hM₀ hb hD
  suffices h : ∃ E : Fin 3 → Event → X, IsFermi B E₀ E ∧
      ∀ r, (BoundedPath s b ⊤ r fun t x => frameArray fun i => E i (t,x)) ∧
        SobolevPath s b ⊤ r fun t => classicalGradient fun x => frameArray fun i => E i (t,x) by
    obtain ⟨E,hE,hp⟩ := h
    exact ⟨E,hE,fun E' hE' i t ht x => hE.unique hE' i ht x,fun t ht => hE.frame h₀ ht,hp⟩
  rcases B.le.eq_or_lt with hs | hs
  · refine ⟨fun i z => E₀ i z.2,⟨fun i => ?_,fun _ _ => rfl,fun h => absurd h hs.not_lt⟩,
      fun r => ⟨boundedPath_const (hc r) s b,sobolevPath_const (hD r) s b⟩⟩
    subst hs
    exact familySmooth_singleton.mpr (hE₀ i)
  · obtain ⟨M,hM,hMS,hMB,hMd⟩ := matrix_solution hs B.coefficient_path
      (fun t ht => B.coefficient_continuous ht) hc
    have hsm : ∀ t ∈ Icc s b, ContDiff ℝ ∞ (M t) := fun t ht =>
      (family_smooth B.le hMB).slice B.le ht
    have hE (i : Fin 3) : FamilySmooth s b fun z : Event => column i (M z.1 z.2) :=
      family_smooth B.le fun r => linear_bounded (column i) (hMB r)
    refine ⟨fun i z => column i (M z.1 z.2),⟨hE,fun i x => ?_,fun _ i => ?_⟩,fun r => ⟨hMB r,?_⟩⟩
    · change column i (M s x) = E₀ i x
      rw [hM]
      rfl
    · refine (Leaf.fermi_lift B.space (full_smooth hs (hE i))).mpr fun t x => ?_
      have ht : t.val ∈ Icc s b := B.full hs ▸ t.property
      have hd := linear_hasDeriv (column i) (hMd t.val ht x)
      have hc : Leaf.coefficient B.space t.val x = _ := Leaf.coefficient_eq B.space t x
      rw [hc,column_mul] at hd
      exact (congrArg (fun J : Set ℝ => derivWithin (fun u => column i (M u x)) J t.val)
        (B.full hs)).trans (hd.derivWithin (uniqueDiffOn_Icc hs t.val ht))
    · have h₁ := ((hMS (r+1)).gradient fun t ht => (hsm t ht).sub hM₀).add
        (sobolevPath_const (hD r) s b)
      refine h₁.congr fun t ht => funext fun x => PiLp.ext fun j => ?_
      have hdM := ((hsm t ht).differentiable (by simp) x).hasFDerivAt
      have hd₀ := (hM₀.differentiable (by simp) x).hasFDerivAt
      have hd := (hdM.sub hd₀).fderiv
      change fderiv ℝ (M t) x (axis j) = fderiv ℝ (fun x => M t x - M₀ x) x (axis j) +
        fderiv ℝ M₀ x (axis j)
      refine Eq.trans ?_ (congrArg (fun L : X →L[ℝ] Mat₃ => L (axis j) + fderiv ℝ M₀ x (axis j))
        hd).symm
      exact (sub_add_cancel _ _).symm

end BufferData
end Curvature.Coulomb
