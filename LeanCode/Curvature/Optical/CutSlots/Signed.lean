import Curvature.Optical.CutSlots.Curvature

/-!
# Signed curvature components on open and closed cuts

The rows of `st:ff098-1:slots` have the exact normalization of
`st:mainresultpres:retained-null:algebra` with V in the second
volume column. No chart is needed in the definitions of the signed
components, even for an included time face.
-/

open Filter Set Module Manifold IsManifold TopologicalSpace
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical

open NormalFoliation Atlas

variable {E M V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

local notation "S" => 𝓘(ℝ,E)
local notation "A" => 𝓘(ℝ,ℝ × E)

namespace CutLevel

variable {C : CutLevel E M} {v : ℝ} {p : C.level v}
    {s : Screen V} (L : C.Lift p s)

/-- Four scalar or one-form curvature components at the point. -/
structure Signed (C : CutLevel E M) {v : ℝ} (p : C.level v) where
  rho : ℝ
  sigma : ℝ
  beta : C.tangent p → ℝ
  betaBar : C.tangent p → ℝ

def Lift.signed (o : Orientation ℝ V Slot) (F : Tensor V 0 4) : C.Signed p where
  rho := Contraction.scalar s F
  sigma := Contraction.scalar s (Bel.leftDual s.flat o F)
  beta x := (1/2) * Bel.value F (L.e x).val (s.T + s.N) (s.T - s.N) (s.T + s.N)
  betaBar x := (1/2) * Bel.value F (L.e x).val (s.T - s.N) (s.T - s.N) (s.T + s.N)

end CutLevel

namespace Negative.Cut

variable {I : Opens ℝ} {a : Data (E := E) I M} {O : Set (I × M)}
    {f : Negative a O} {t : I} {v : ℝ} (K : f.Cut t v)
    (p : (f.cutLevel t).level v)

def signed : (f.cutLevel t).Signed p :=
  letI := tangent_finite A (t,p.val)
  (f.cutLift t p).signed (K.orientation.fibre (t,p.val)) (a.smooth.curvatureTensor (t,p.val))

theorem signed_values (x : (f.cutLevel t).tangent p) :
    let q := (t,p.val)
    let w := ((f.cutLift t p).e x).val
    (K.signed p).rho = f.rho q ∧ (K.signed p).sigma = f.sigma q (K.orientation.fibre q) ∧
      (K.signed p).beta x = a.smooth.four q w (f.L q) (f.B q) (f.L q) / 2 ∧
      (K.signed p).betaBar x = a.smooth.four q w (f.B q) (f.B q) (f.L q) / 2 := by
  letI := tangent_finite A (t,p.val)
  intro q w
  refine ⟨f.scalar_eq q,rfl,?_,?_⟩
  · change 1/2 * Bel.value (a.smooth.curvatureTensor q) w (f.L q) (f.B q) (f.L q) = _
    rw [Negative.curvature_value]
    ring
  · change 1/2 * Bel.value (a.smooth.curvatureTensor q) w (f.B q) (f.B q) (f.L q) = _
    rw [Negative.curvature_value]
    ring

end Negative.Cut

namespace ClosedData.Cut

variable {a c t v : ℝ} {d : ClosedData a c E M} {ht : t ∈ Icc a c} (K : d.Cut ht v)
    (p : (d.cutLevel ht).level v)

def signed : (d.cutLevel ht).Signed p :=
  letI := tangent_finite S p.val
  (d.cutLift ht p).signed (K.orientation.fibre (t,p.val)) (d.cutCurvature (t,p.val))

theorem signed_slots {e : Basis (Fin 2) ℝ ((d.cutLevel ht).tangent p)} (he : K.PositiveFrame p e) :
    letI := tangent_finite S p.val
    CutLevel.Slots (d.screen (t,p.val) (d.cut_mem ht p)) (K.orientation.fibre (t,p.val))
      (d.cutCurvature (t,p.val)) (fun i => ((d.cutLift ht p).e (e i)).val) := by
  letI := tangent_finite S p.val
  exact (d.cutLift ht p).slots (e := e) he (d.cutCurvature_weyl (d.cut_mem ht p))

end ClosedData.Cut
end Curvature.Optical
