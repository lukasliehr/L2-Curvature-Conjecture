import Curvature.Geometry.OpticalBasic.Section
import Curvature.Geometry.OpticalBasic.Opposite
import Curvature.Geometry.OpticalBasic.Connection
import Curvature.Geometry.OpticalBasic.Tensor
import Curvature.Geometry.OpticalBasic.Frame

/-!
# Elementary optical identities

Lemma `st:geometry:optical-basic`. The two metric product rules apply
on every open subdomain, with the full generator in the derivative slot.
The local frame construction uses only the screen data on that subdomain.
-/

open Filter Module Set IsManifold Bundle TopologicalSpace
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.Phase
open NormalFoliation

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {I : Opens ℝ} {a : Data (E := E) I M} {U : Set (I × M)}
    (f : Phase a U) {p : I × M}

local notation "A" => 𝓘(ℝ,ℝ × E)
local notation "S" => 𝓘(ℝ,E)

variable {W : Set (I × M)}

theorem generator_metric (ho : IsOpen W) (hw : W ⊆ U) (hp : p ∈ W)
    {X Y : TangentField (ℝ × E) (I × M)}
    (hX : (f.screen.restrict ho hw).IsVector X)
    (hY : (f.screen.restrict ho hw).IsVector Y) :
    act f.L (fun q => a.metric q (X q) (Y q)) p =
      a.metric p (f.screen.vectorDerivative f.L X p) (Y p) +
      a.metric p (X p) (f.screen.vectorDerivative f.L Y p) :=
  (f.screen.restrict ho hw).vector_pair hX hY hp f.L

theorem generator_norm {ι : Type*} [Fintype ι] [DecidableEq ι] {b : Basis ι ℝ (ℝ × E)}
    (ho : IsOpen W) (hw : W ⊆ U) (hp : p ∈ W) {q : ℕ} {F : Tensor.Field (ℝ × E) (I × M) 0 q}
    (hF : (f.screen.restrict ho hw).IsForm b F) :
    act f.L ((f.screen.restrict ho hw).normSq F) p =
      2 * (f.screen.restrict ho hw).pair ((f.screen.restrict ho hw).derivative b f.L F) F p :=
  (f.screen.restrict ho hw).tensor_norm hF hp f.L

end Curvature.Optical.Phase
