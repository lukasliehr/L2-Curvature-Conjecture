import Curvature.Graph.Intrinsic.Bounds.Basic
import Curvature.Graph.Intrinsic.Bounds.Polynomial
import Curvature.Graph.CoefficientFormula.Maps
import Curvature.Graph.FirstJets.Paths

/-!
# Wave components of the metric and its ordered partials

For `st:a15-induced:persistence`, work in the ambient wave domain
before evaluating along the graph. The compact metric region
controls the form and its inverse. Each partial of the form is
the image of the corresponding symmetric matrix partial.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Matrix.Norms.L2Operator
noncomputable section

namespace Curvature.Graph.Intrinsic
open Sobolev (axis)
open WaveAtlas (Layout Input)
open WaveAtlas.Construction (Plan Output)
open Strip (metric matrix path maximum)
open Labels (patch working extended)
local notation "I" => 𝓘(ℝ,X)
variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace X Y]
    [IsManifold I ∞ Y] [T2Space Y] [SecondCountableTopology Y]
    [ConnectedSpace Y] [NoncompactSpace Y]
    {r R Λ M : ℝ} {N : ℕ} {L : Layout Y r R N}
    {ι : Type*} {B : ℕ → ℝ} {P : Input L ι Λ M B} {Z : Plan L Λ M}
    (O : Output Z P) (α : ι) (i : Strip.Index Z)

open CoefficientFormula (form)
open Einstein.Filled.Ordered (word_smooth)
open Sobolev (directional)

def metricCap (Λ : ℝ) :=
  max 0 (sSup ((fun c => ‖form c‖ + ‖(form c).inverse‖) '' Einstein.canonicalSet (2*Λ)))

theorem metricCap_nonneg (Λ : ℝ) : 0 ≤ metricCap Λ := le_max_left _ _

theorem form_bounds {m : Einstein.Sym 4} (hm : m ∈ Einstein.canonicalSet (2*Λ)) :
    ‖form m‖ ≤ metricCap Λ ∧ ‖(form m).inverse‖ ≤ metricCap Λ := by
  let f (z : Einstein.Sym 4) := ‖form z‖ + ‖(form z).inverse‖
  have hi : ContinuousOn (fun z => (form z).inverse) (Einstein.canonicalSet (2*Λ)) := by
    intro z hz
    have hj : (form z).IsInvertible := RicciCoordinates.form_invertible (Einstein.det_ne_zero hz.1)
    exact ((hj.contDiffAt_map_inverse (n := ∞)).continuousAt.comp form.continuous.continuousAt).continuousWithinAt
  have hc : ContinuousOn f (Einstein.canonicalSet (2*Λ)) :=
    form.continuous.norm.continuousOn.add hi.norm
  have he : f m ≤ metricCap Λ :=
    (le_csSup ((Einstein.canonicalSet_compact (2*Λ)).image_of_continuousOn hc).bddAbove
      (mem_image_of_mem f hm)).trans (le_max_right _ _)
  exact ⟨(le_add_of_nonneg_right (norm_nonneg _)).trans he,
    (le_add_of_nonneg_left (norm_nonneg _)).trans he⟩

theorem form_jet {G : Einstein.X → Einstein.Sym 4} {U : Set Einstein.X} (ho : IsOpen U)
    (hg : ContDiffOn ℝ ∞ G U) (l : List (Fin 4)) {z : Einstein.X} (hz : z ∈ U) :
    TensorJets.jet l (Einstein.metric G) z = form (directional (l.map axis) G z) := by
  induction l generalizing z with
  | nil => rfl
  | cons a l ih =>
    let f := directional (l.map axis) G
    have hd : DifferentiableAt ℝ f z :=
      ((word_smooth ho hg l).contDiffAt (ho.mem_nhds hz)).differentiableAt (by simp)
    have he : TensorJets.jet l (Einstein.metric G) =ᶠ[𝓝 z] form ∘ f :=
      (ho.eventually_mem hz).mono fun _ hy => ih hy
    change fderiv ℝ (TensorJets.jet l (Einstein.metric G)) z (axis a) =
      form (fderiv ℝ f z (axis a))
    rw [he.fderiv_eq,(form.hasFDerivAt.comp z hd.hasFDerivAt).fderiv]
    rfl

theorem directional_bound (l : List (Fin 4)) {t : ℝ} (ht : t ∈ Strip.times Z) (x : X) :
    ‖TensorJets.jet l (metric O α i) (path O α i (t,x))‖ ≤
      ‖form‖ * maximum O α i l.length x := by
  have ho := Einstein.Iteration.isOpen_openSlab (2*Z.c.T)
  have hg : ContDiffOn ℝ ∞ (matrix O α i) (Einstein.Iteration.openSlab (2*Z.c.T)) :=
    Z.D.metric_smooth O.W.Q α (Strip.key Z i)
  have hz := Strip.path_mem O α i ht x
  rw [Strip.metric,form_jet ho hg l hz]
  refine (form.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  refine le_trans ?_ (Strip.le_maximum O α i l.length x ht)
  let y := Strip.spatial O α i (t,x)
  change _ ≤ ‖WaveAtlas.JetBounds.entries l.length (matrix O α i) (Einstein.point t y)‖
  rw [WaveAtlas.JetBounds.norm_entries ho hg l.length (t := t) (x := y) hz]
  have hw := PiLp.norm_apply_le (Einstein.Filled.Ordered.array l.length (matrix O α i) t y) l.get
  simp only [Einstein.Filled.Ordered.array,WithLp.ofLp_toLp,List.ofFn_get,Einstein.norm_entryEquiv] at hw
  exact (Einstein.op_le_entryNorm _).trans hw

end Curvature.Graph.Intrinsic
