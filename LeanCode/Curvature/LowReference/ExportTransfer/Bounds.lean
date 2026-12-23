import Curvature.Analysis.Lorentz.Slices
import Curvature.LowReference.ExportTransfer.Leaves
import Curvature.Recovery.Order.Quantities
import Curvature.Strategy.Selected.Dual

/-!
# Bounds and the normalized potential in the second clock

For `st:fd180-7:cartan`. The bounds (LB1) and the normalization of the potential pass from a framed
slab to a second framed slab with the same leaves. The weak norm of a smooth array is a Borel
function of time on every framed slab, since it is a supremum over positive rational levels of Borel
functions.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ContDiff ENNReal Manifold Topology
noncomputable section

namespace Curvature.LowReference.ExportTransfer

open Cartan (Potential)
open Cartan.Remainder (weakSlice)
open Connection (Level Setting)
open DivCurl (arrayNorm)
open Green (covectorLength)
open Harmonic (X volumeMeasure)
open Recovery

variable {E₀ H₀ M₀ E H M : Type*} [NormedAddCommGroup E₀] [InnerProductSpace ℝ E₀]
  [FiniteDimensional ℝ E₀] [TopologicalSpace H₀] [TopologicalSpace M₀] [ChartedSpace H₀ M₀]
  {I₀ : ModelWithCorners ℝ E₀ H₀} [IsManifold I₀ ∞ M₀] {g₀ : BilinearField I₀ M₀} {t₀ : M₀ → ℝ}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]
  {g : BilinearField I M} {t : M → ℝ} {C₀ : Setting I₀ g₀ t₀} {C : Setting I g t}
  {J₀ J : Time.Interval} {j₀ : J₀ → X → M₀} {P : J → Type*} [∀ s, TopologicalSpace (P s)]
  [∀ s, ChartedSpace X (P s)] [∀ s, IsManifold 𝓘(ℝ,X) ∞ (P s)]
  [∀ s, SecondCountableTopology (P s)] [∀ s, MeasurableSpace (P s)] [∀ s, BorelSpace (P s)]
  {j : ∀ s, P s → M}

/-! ### Measurability of the weak norm -/

/-- The weak norm of a smooth array is a Borel function of the clock, also at the caps. -/
theorem weakSlice_measurable [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    (h : FramedSlab C J P j) {κ : Type*} [Fintype κ] {U : M → κ → ℝ} (hU : SmoothArray I U) :
    Measurable (weakSlice h.leaves U) := by
  have hm : Measurable fun p => arrayNorm (U p) := measurable_length hU.continuous.measurable
  refine Lorentz.measurable_weak_slices (μ := h.leaves.measure)
    (f := fun s x => arrayNorm (U (j s x))) (fun a _ => ?_) (by norm_num)
  have hs : MeasurableSet {p : M | (a:ℝ) < ‖arrayNorm (U p)‖} :=
    measurableSet_lt measurable_const hm.norm
  refine (congrArg Measurable (funext fun s => ?_)).mp
    (h.borel.integral _ ((measurable_const (a := (1:ℝ≥0∞))).indicator hs))
  have hp : MeasurableSet {x : P s | (a:ℝ) < ‖arrayNorm (U (j s x))‖} :=
    (h.borel.map s) hs
  exact (lintegral_indicator_one hp)

namespace SameLeaves

variable {h₀ : FramedSlab C₀ J₀ (fun _ => X) j₀} {h : FramedSlab C J P j} {e : J ≃ᵐ J₀}
  {y : J → X → M} (S : SameLeaves h₀ h e y) {s : Fin 4 → ℝ}
  (m : Matched C₀ C (firstPoint j₀ e) (secondPoint y) s) {B₀ : Potential I₀ M₀} {B : Potential I M}
include S m

/-- The bounds (LB1) pass to the second clock. -/
theorem leafBounds (hB : ∀ l z α β, B.B l (secondPoint y z) α β =
      s α * s β * B₀.B l (firstPoint j₀ e z) α β) {K ε K' ε' : ℝ} (h₁ : K * ε ≤ K' * ε')
    (h₂ : K * ε ^ 2 ≤ K' * ε' ^ 2) (F : h₀.LeafBounds B₀ K ε) : h.LeafBounds B K' ε' := by
  obtain ⟨rA,r₀,rF,rR,ra,rk⟩ := m.fields
  obtain ⟨sA,s₀,-,-,-,-⟩ := fields_smooth C
  obtain ⟨sA',s₀',-,-,-,-⟩ := fields_smooth C₀
  have rB := m.potential hB
  have rE := m.error hB
  have sB : SmoothArray I (matrices B.B) := fun a => B.smooth a.1 a.2.1 a.2.2
  have sB' : SmoothArray I₀ (matrices B₀.B) := fun a => B₀.smooth a.1 a.2.1 a.2.2
  have k₁ := ENNReal.ofReal_le_ofReal h₁
  have k₂ := ENNReal.ofReal_le_ofReal h₂
  refine ⟨fun τ => ?_,fun τ => ?_,fun τ => ?_,fun τ => ?_,fun τ => ?_⟩
  · rw [S.meet rA,S.meet rF,S.meet ra,S.meet rk]
    exact (F.connection (e τ)).trans k₁
  · rw [S.slice rR,S.slice (m.grad sA' sA rA),S.slice (m.time sA' sA rA),
      S.slice (m.jet sB' sB rB 2),
      S.slice (m.grad (sB'.time (C := C₀)) (sB.time (C := C)) (m.time sB' sB rB)),
      S.meet (m.grad sB' sB rB),S.slice (m.time sB' sB rB)]
    exact (F.energy (e τ)).trans k₁
  · rw [S.meet (m.grad (curlError_smooth C₀ B₀.smooth) (curlError_smooth C B.smooth) rE)]
    exact (F.error (e τ)).trans k₂
  · rw [S.slice (m.grad s₀' s₀ r₀)]
    exact (F.temporal (e τ)).trans k₁
  · rw [S.slice ra]
    exact (F.acceleration (e τ)).trans k₁

/-- The normalization `-Δ_t B_i = (curl A)_i` with `B_i ∈ L⁶`, `dB_i ∈ L²` passes to the second
clock. -/
theorem normalized [∀ s, T2Space (P s)] (hB : ∀ l z α β, B.B l (secondPoint y z) α β =
      s α * s β * B₀.B l (firstPoint j₀ e z) α β) (N : h₀.Normalized B₀) : h.Normalized B := by
  refine FramedSlab.normalized_iff.mpr fun i α β τ => ?_
  obtain ⟨n₁,n₂,n₃⟩ := FramedSlab.normalized_iff.mp N i α β (e τ)
  have hc : s α * s β * (s α * s β) = 1 := by rw [mul_mul_mul_comm,m.square,m.square,one_mul]
  have r : Signed (firstPoint j₀ e) (secondPoint y) (fun _ : Unit => s α * s β)
      (single fun q => B₀.B i q α β) (single fun q => B.B i q α β) :=
    ⟨fun _ => hc,fun z _ => hB i z α β⟩
  have e₀ : SmoothArray I₀ (single fun q => B₀.B i q α β) := fun _ => B₀.smooth i α β
  have e₁ : SmoothArray I (single fun q => B.B i q α β) := fun _ => B.smooth i α β
  have hj : Continuous (j τ) := (h.level τ).smooth.continuous
  have hl : covectorLength (inducedField 𝓘(ℝ,X) I (j τ) g)
      (mvfderiv 𝓘(ℝ,X) fun x => B.B i (j τ x) α β) =
        fun x => arrayNorm (grad C (single fun q => B.B i q α β) (j τ x)) :=
    funext fun x => length_restrict C (h.level τ) (B.smooth i α β) x
  have hl₀ : covectorLength (inducedField 𝓘(ℝ,X) I₀ (j₀ (e τ)) g₀)
      (mvfderiv 𝓘(ℝ,X) fun x => B₀.B i (j₀ (e τ) x) α β) =
        fun x => arrayNorm (grad C₀ (single fun q => B₀.B i q α β) (j₀ (e τ) x)) :=
    funext fun x => length_restrict C₀ (h₀.level (e τ)) (B₀.smooth i α β) x
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,fun x => ?_⟩
  · exact (h.leaf_smooth (B.smooth i α β) τ).continuous.aestronglyMeasurable
  · refine (S.norm (f₀ := fun q => B₀.B i q α β) (f := fun q => B.B i q α β) τ
      (fun x => ?_) 6).trans_lt n₁.2
    have hu : ‖s α * s β‖ = 1 := by
      have h₁ : ‖s α * s β‖ * ‖s α * s β‖ = 1 := by rw [← norm_mul,hc,norm_one]
      nlinarith only [h₁,norm_nonneg (s α * s β)]
    exact (congrArg Norm.norm (hB i (τ,x) α β)).trans ((norm_mul _ _).trans
      (by rw [hu,one_mul]; rfl))
  · rw [hl]
    exact (measurable_length
      ((e₁.grad (C := C)).continuous.comp hj).measurable).aestronglyMeasurable
  · rw [hl]
    refine (S.slice (m.grad e₀ e₁ r) 2 τ).trans_lt ?_
    rw [hl₀] at n₂
    exact n₂.2
  · obtain ⟨a,ha,-,-⟩ := exists_label C (h.level τ) (S.level τ)
    have h₁ := m.lap (B₀.smooth i α β) (B.smooth i α β) (fun z => hB i z α β) (τ,a x)
    have h₂ := m.curlA i (τ,a x) α β
    have h₃ : -C₀.lap (fun p => B₀.B i p α β) (firstPoint j₀ e (τ,a x)) =
        Recovery.curlA C₀ i (firstPoint j₀ e (τ,a x)) α β := n₃ (a x)
    have hx : secondPoint y (τ,a x) = j τ x := ha x
    rw [hx] at h₁ h₂
    rw [h₁,h₂,← h₃,mul_neg]

end SameLeaves

end Curvature.LowReference.ExportTransfer
