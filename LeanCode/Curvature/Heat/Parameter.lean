import Curvature.Heat.Parameter.Family

/-!
# Measurable calculus from compact tests

Lemma `st:heat-b:parameter`. The time σ-algebra is the completion of
Lebesgue measure on the closed interval. The parameter theorem uses
the actual real Levi-Civita tensor form in orthonormal coordinates.
Both the input and the readout are defined at every time. No uniform
bound on the comparison constants or the frame gradients is used.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff Topology InnerProductSpace Real
noncomputable section

namespace Curvature.Heat.Parameter

open Sharp.Frame (Leaf)
attribute [local instance] InnerProductSpace.complexToReal
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 900000

/-- Any smooth orthonormal frame can be used, without an integral
condition on its derivative. -/
def unrestricted {c : ℝ} (P : Plane.Comparable c)
    (e : Plane.X → Sharp.Frame.Basis₂)
    (he : ∀ i, ContDiff ℝ ∞ (fun x => e x i))
    (ho : ∀ x i j, P.g x (e x i) (e x j) = if i = j then 1 else 0) : Leaf c ⊤ :=
  ⟨P,e,he,ho,le_top⟩

abbrev Time (T : ℝ) := ↥(Icc (0:ℝ) T)

/-- The completed σ-algebra of the closed interval, including both caps. -/
@[implicit_reducible] def completed (T : ℝ) : MeasurableSpace (Time T) :=
  inferInstanceAs (MeasurableSpace (NullMeasurableSpace (Time T)
    ((volume : Measure ℝ).comap Subtype.val)))

private theorem completed_opens (T : ℝ) : borel (Time T) ≤ completed T := by
  refine OpensMeasurableSpace.borel_le.trans ?_
  exact fun _ hs => hs.nullMeasurableSet

variable {T : ℝ} {K : Time T → ℝ} {M : Time T → ℝ≥0∞}
    {L : ∀ t, Leaf (K t) (M t)} {r : ℕ}

/-- The bound index can be identically ⊤. In that case the last field of
a leaf is automatic by `le_top`, for every smooth orthonormal frame. -/
theorem measurable_calculus (hT : T ∈ Ioc 0 1) (h : Joint L)
    (g : Symbol) {u : Time T → Lists r} (hu : StronglyMeasurable[completed T] u) :
    StronglyMeasurable[completed T] (fun t => op (L t) r g (u t)) ∧
    Measurable[completed T,_] (fun t =>
      ‖(((L t).bundle r).realForm (L t).P).op g ((S (L t) r).symm (u t))‖) := by
  letI : Nonempty (Time T) := ⟨⟨0,left_mem_Icc.mpr hT.1.le⟩⟩
  letI : MeasurableSpace (Time T) := completed T
  letI : OpensMeasurableSpace (Time T) := ⟨completed_opens T⟩
  exact h.calculus g hu

end Curvature.Heat.Parameter
