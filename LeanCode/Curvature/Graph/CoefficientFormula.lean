import Curvature.Graph.CoefficientFormula.Weak
import Curvature.Graph.CoefficientFormula.Bound
import Curvature.Graph.CoefficientFormula.Joint

/-!
# The coefficient decomposition on the closed strip

For `st:fd030-3:coefficients`, the untraced estimate holds for
the signed classical second form in the actual wave chart. The
identity and the estimate do not require the height to extend
to a larger spatial domain.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Matrix.Norms.L2Operator
noncomputable section

namespace Curvature.Graph.CoefficientFormula

open Sobolev (axis)
open Einstein (point Sym)
open FirstJets (Jet E N V U gram good)

open WaveAtlas (Layout Input)
open WaveAtlas.Construction (Plan Output)
open Einstein.Iteration (openSlab isOpen_openSlab point_mem_openSlab)
open Strip (metric matrix path key)
local notation "I" => 𝓘(ℝ,X)
variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace X Y]
    [IsManifold I ∞ Y] [T2Space Y] [SecondCountableTopology Y]
    [ConnectedSpace Y] [NoncompactSpace Y]
    {r R Λ M : ℝ} {N₀ : ℕ} {L : Layout Y r R N₀}
    {ι : Type*} {b : ℕ → ℝ} {P : Input L ι Λ M b} {Z : Plan L Λ M}
    (O : Output Z P) (α : ι) (i : Strip.Index Z) {t : ℝ}

def classicalEntry (G : MetricField) (F : WaveMap) (f : X → ℝ) (x : X) (a b : Fin 3) : ℝ :=
  let n := fun y => normal G F (f y,y) (fderiv ℝ f y)
  let e := tangent F (f x,x) (fderiv ℝ f x)
  let z := F (f x,x)
  Neg.neg (G z (fderiv ℝ n x (axis a) + Chart.christoffel G z (e a) (n x)) (e b))

theorem assemble {G : MetricField} {F : WaveMap} {U : Set Einstein.X} {V : Set Param}
    {Ω : Weighted.Region} {f : X → ℝ} {x : X}
    (hG : Chart.IsMetricOn G U) (hV : IsOpen V) (hZ : ContDiffOn ℝ ∞ F V)
    (hm : MapsTo F V U) (ht : ∀ z ∈ V, G (F z) (timeVector F z) (timeVector F z) < 0)
    (hf : ContDiffOn ℝ 2 f Ω) (hgraph : ∀ y ∈ Ω, (f y,y) ∈ V)
    (hpos : ∀ y ∈ Ω, (induced G F (f y,y) (fderiv ℝ f y)).PosDef) (hx : x ∈ Ω)
    {C : ℝ}
    (hb : ‖secondForm G F (f x,x) (fderiv ℝ f x) (fderiv ℝ (fderiv ℝ f) x)‖ ≤ C) :
    ∃ k : FormArray, (∀ a b, k (a,b) = classicalEntry G F f x a b) ∧ ‖k‖ ≤ C :=
  ⟨_,secondForm_classical hG Ω.isOpen hV hZ hm ht hf hgraph hpos hx,hb⟩

set_option maxRecDepth 8192 in
theorem classical_bound {Ω : Weighted.Region} {f : X → ℝ}
    (hΩ : (Ω : Set X) ⊆ Labels.extended Z.selection i)
    (ht : ∀ x ∈ Ω, f x ∈ Strip.times Z)
    (hp : ∀ x ∈ Ω, ‖fderiv ℝ f x‖ ≤ FirstJets.slope Z.c.C Z.c.a)
    {x : X} (hx : x ∈ Ω) :
    ‖secondForm (metric O α i) (path O α i) (f x,x) (fderiv ℝ f x)
      (fderiv ℝ (fderiv ℝ f) x)‖ ≤ cost Z *
        (‖hessianArray (fderiv ℝ (fderiv ℝ f) x)‖ + Strip.maximum O α i 1 x +
          Strip.maximum O α i 1 x ^ 2 + Strip.maximum O α i 2 x) :=
  secondForm_bound O α i (t := f x) (x := x) (p := fderiv ℝ f x) (ht x hx)
    (hΩ hx) (hp x hx) (fderiv ℝ (fderiv ℝ f) x)

end Curvature.Graph.CoefficientFormula
