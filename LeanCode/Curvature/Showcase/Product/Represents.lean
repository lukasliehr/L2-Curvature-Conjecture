import Curvature.Coulomb.Window.SmoothCap
import Curvature.Showcase.Data.Metric
import Curvature.Showcase.Product.Clock
import Curvature.Terminal.Collar.Attach

/-!
# The spacetime of a development of the showcase

The lapse and the metrics of a development of the showcase on `[0,T]` define a smooth Lorentzian
metric `-n² dt² + g_t` on the manifold `[0,T] × S`, since smoothness on the closed slab gives
smooth extensions across both caps. Its normal parametrization by the identity has the lapse, the
metrics and the second forms of the development in the labels.
-/

open Filter Module Set Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section
set_option synthInstance.maxSize 1024

namespace Curvature.Showcase.Product

open Terminal.Collar (leafCharts leafManifold span)

attribute [local instance] Time.Domain.charts Time.Domain.manifold leafCharts leafManifold

universe u

local notation "𝓘₃" => 𝓘(ℝ, E3)

/-- A field of forms is smooth when its entries are. The parameter may be any normed space. -/
theorem forms_contDiffOn {E Y ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [Fintype ι]
    (b : Basis ι ℝ E) {A : Y → Chart.Form E} {U : Set Y}
    (h : ∀ i j, ContDiffOn ℝ ∞ (fun y => A y (b i) (b j)) U) : ContDiffOn ℝ ∞ A U := by
  have H : ContDiffOn ℝ ∞ (fun y => Chart.fromEntries b (fun i j => A y (b i) (b j))) U := by
    unfold Chart.fromEntries
    exact ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ => (h i j).smul contDiffOn_const
  exact H.congr fun _ _ => (Chart.fromEntries_eq b _).symm

variable {D : InitialData.{u}} {T : ℝ}

/-- The lapse and the metrics of a development of the showcase. -/
def fields (E : Development D T) (hT : 0 < T) : Fields (span hT).toDomain D.S where
  n := E.n
  γ s := (E.g s).inner
  n_pos := E.positive
  symm s _ := (E.g s).symm
  pos s _ := (E.g s).pos
  smooth_n a _ hz := Coulomb.Window.Cap.germ hT (chartAt E3 a).open_target (E.smooth_n a) hz
  smooth_γ a _ hz := Coulomb.Window.Cap.germ hT (chartAt E3 a).open_target
    (forms_contDiffOn Initial.basis fun i j => (E.smooth_g a i j).congr fun w _ =>
      (comp_apply (E.g w.1).inner (chartAt E3 a) w.2 i j).symm) hz

/-- The identity parametrization of `[0,T] × S` represents the fields of the development. -/
theorem represents (E : Development D T) (hT : 0 < T) (a : (span hT).toDomain) :
    Represents (fields E hT).space ((fields E hT).parametrization a) T E.n E.g E.k where
  carrier := rfl
  lapse _ hs x := Fields.label_lapse (P := fields E hT) a hs x
  metric _ hs := Fields.label_metric (P := fields E hT) a hs
  second s hs := Fields.label_second (P := fields E hT) a hs fun x u v => E.second_form s hs x u v

end Curvature.Showcase.Product
