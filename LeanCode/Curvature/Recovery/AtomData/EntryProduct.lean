import Curvature.Cartan.Slab.Potential
import Curvature.Recovery.Datum.Product
import Curvature.Recovery.WordLinear
import Curvature.Strategy.Framed.Product
import Curvature.Strategy.Selected.LabelMap

/-!
# The wave product of a framed product

For Lemma `st:fd179-1:atoms`. The waves live on the product `[0,S] × ℝ³` in the coordinates `(t,x)`
and the recovery norms on the leaves of a framed slab. The coordinates of a framed product over
`[0,S]` give a wave product. The map from the wave product to the leaves is étale and carries the
metric and the adapted frame. The scalar entries `(d_W B)_l` are functions on the slab, and their
pullbacks are functions on the wave product and on each of its windows.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ContDiff ENNReal Manifold Topology
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Recovery.AtomData

open Angular (Space)
open Connection (Setting)
open Optical.Lapse (slab)
open Optical.Lapse.Labels (e_push map_deriv map_etale metric_push)
open Optical.NormalData (Event)
open Optical.NormalizedPhase.Interval
open ProductSlab (Window)

attribute [local instance] Time.Domain.charts Time.Domain.manifold

local notation "A" => Optical.NormalizedPhase.Interval.model

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M} {t : M → ℝ}
  {C : Setting I g t} {S Λ : ℝ} (P : FramedProduct C 0 S Λ)

/-- The metric, the lapse and the adapted frame in the coordinates `(t,x)`. -/
def labels : Optical.Lapse.Framed S := Optical.Lapse.Labels.framed P.normalProduct C

theorem labels_maximal : (labels P).Maximal :=
  Optical.Lapse.Labels.maximal (P := P.normalProduct) (C := C)

/-- The wave product `[0,S] × ℝ³` of a framed product, with the metric and the adapted frame of
the slab in the coordinates `(t,x)`. -/
def product : ProductSlab.Framed S where
  pos := P.lt
  le_one := (sub_zero S).symm.trans_le P.width
  G := (labels P).field
  frame := Optical.Lapse.Framed.setting (labels_maximal P)
  product := (labels P).field_form
  vacuum := Optical.Lapse.Framed.setting_vacuum (hm := labels_maximal P)
    (Optical.Lapse.Labels.vacuum P.slab.vacuum)
  coulomb := (Optical.Lapse.Framed.setting_coulomb (hm := labels_maximal P)).mpr
    (Optical.Lapse.Labels.coulomb P.slab.coulomb)

/-- The point of the slab with the coordinates `(t,x)`, for the times of a window. -/
def place (W : Window S) (q : W.J × Space) : M := P.point (incl q)

/-- A time of a window as a time of the slab. -/
def timeOf (W : Window S) (r : W.J) : P.J := ⟨r.val,W.sub r.property⟩

theorem place_leaf (W : Window S) (r : W.J) (x : Space) :
    place P W (r,x) = P.leaf (timeOf P W r) x := P.point_leaf (timeOf P W r) x

/-- The wave product Q is the framed product P in the coordinates `(t,x)`. The map to the leaves is
étale and carries the metric and the adapted frame of Q to those of P. -/
structure SameProduct (Q : ProductSlab.Framed S) (P : FramedProduct C 0 S Λ) : Prop where
  etale : ProductSlab.Etale A I (place P Q.full)
  metric : Q.G = inducedField A I (place P Q.full) g
  frame : ∀ q μ, mfderiv A I (place P Q.full) q (Q.frame.e μ q) = C.e μ (place P Q.full q)

/-- The wave product of a framed product is that product in the coordinates `(t,x)`. -/
theorem same_product : SameProduct (product P) P where
  etale := map_etale P.normalProduct
  metric := by
    funext q
    refine ContinuousLinearMap.ext fun u => ContinuousLinearMap.ext fun v => ?_
    have hz : (incl q : Event) ∈ slab S := ⟨q.1.property,mem_univ _⟩
    have h (w : TangentSpace A q) := map_deriv P.normalProduct q w
    refine (metric_push (e := C.frame) P.normalProduct hz (dι q u) (dι q v)).trans ?_
    exact (congrArg₂ (fun a b => g (P.point (incl q)) a b) (h u) (h v)).symm
  frame q μ := by
    have hz : (incl q : Event) ∈ slab S := ⟨q.1.property,mem_univ _⟩
    refine (map_deriv P.normalProduct q _).trans ?_
    refine (congrArg _ (Optical.Lapse.Framed.dι_e (hm := labels_maximal P) q μ)).trans ?_
    exact e_push (P := P.normalProduct) (C := C) hz μ

/-- The scalar entry `(d_V B)_l` of a potential, one of the 48 entries for each word V. -/
def entry (C : Setting I g t) (B : Cartan.Potential I M) (V : List (Fin 3))
    (l : Fin 3 × Fin 4 × Fin 4) : M → ℝ :=
  LapseWords.dW C V fun p => matrices B.B p l

theorem entry_smooth (B : Cartan.Potential I M) (V : List (Fin 3)) (l : Fin 3 × Fin 4 × Fin 4) :
    SmoothScalar I (entry C B V l) := dW_smooth C V (B.smooth l.1 l.2.1 l.2.2)

end Curvature.Recovery.AtomData
