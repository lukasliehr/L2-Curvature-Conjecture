import Curvature.Optical.Hodge.Codazzi.Rows
import Curvature.Geometry.DifferentialBianchi.Trace

/-!
# Differentiating a metric trace on the transported plane

Use the covariant form of the trace derivative from the differential
Bianchi calculation. This compares the trace slot in the commutator
with the ordinary differential of the scalar trace, for
`st:hodge:codazzi`, also on a fixed cap.
-/

open Filter Set Manifold IsManifold Module
open scoped ContDiff Manifold
noncomputable section

namespace Curvature.Optical.Hodge.Geometry

open ClosedData
open Sharp (X)
open Sharp.Frame (Basis₂ SlabField)
open SectionCurl.Commutator (tensor slice_smooth spatial_tensor correct_apply Γ D D_space)
open Tensor (oneFormEquiv)
open Chart (Form)

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {s : ℝ} (G : Geometry s E M) {z : ℝ × X} {t : ℝ} {e : Basis₂}

local notation "C" => ClosedData.cylinder 0 s X
local notation "J₀" => Time.Domain.closedInterval G.d.lt

theorem form_derivative {F : ℝ × X → Form X} (hF : ContDiffOn ℝ ∞ F C)
    (hz : z ∈ C) (a b c : X) :
    bilinear (G.spatial (tensor F) hz.1 z.2 a) b c =
      fderiv ℝ (SectionCurl.Commutator.slice F z.1) z.2 a b c - (F z (Γ G.γ z a b) c + F z b (Γ G.γ z a c)) := by
  have he := spatial_tensor (J := J₀) (γ := G.γ) hF hz (G.γ_metric hz.1) a
  change bilinear (SectionCurl.spatial (G.γ_metric hz.1) (SectionCurl.Commutator.slice (tensor F) z.1) z.2 a) b c = _
  rw [he,bilinear_ofBilinear,ContinuousLinearMap.toBilinForm_apply,correct_apply,D_space hF hz]

theorem gram_ortho (he : Observer.OrthoFrame (G.γ z).toBilinForm e) :
    Chart.gram (G.γ z) e = 1 := by
  ext i j
  rw [Chart.gram_apply,Matrix.one_apply]
  exact he i j

theorem trace_chart (ht : t ∈ Icc 0 s) (F : ℝ × X → Form X) :
    SectionCurl.Commutator.slice (G.tr (tensor F)) t = Chart.metricTrace (SectionCurl.Commutator.slice G.γ t) (SectionCurl.Commutator.slice F t) := by
  funext y
  have hz : (t,y) ∈ C := ClosedData.mem ht
  obtain ⟨e,he⟩ := G.ortho hz
  have h := (G.P.commutator_metric.chart ht).metricTrace_eq_sum (mem_univ y) e (SectionCurl.Commutator.slice F t)
  have he' : Chart.gram (SectionCurl.Commutator.slice G.γ t y) e = 1 := G.gram_ortho he
  rw [h,he']
  change G.tr (tensor F) (t,y) = _
  rw [G.tr_eq hz he]
  simp [Matrix.one_apply,SectionCurl.Commutator.tensor_apply,SectionCurl.Commutator.slice]

theorem trace_derivative {F : ℝ × X → Form X} (hF : ContDiffOn ℝ ∞ F C)
    (hz : z ∈ C) (he : Observer.OrthoFrame (G.γ z).toBilinForm e) (a : X) :
    oneFormEquiv X (dP (G.tr (tensor F)) z) a =
      ∑ i, bilinear (G.spatial (tensor F) hz.1 z.2 a) (e i) (e i) := by
  have ht := ((slice_smooth (J := J₀) hF hz.1).differentiable (by simp)) z.2
  have h := (G.P.commutator_metric.chart hz.1).metricTrace_deriv (mem_univ z.2) e ht a
  have he' : Chart.gram (SectionCurl.Commutator.slice G.γ z.1 z.2) e = 1 := G.gram_ortho he
  rw [he'] at h
  rw [dP,BroadFace.Chart.dP_apply]
  change fderiv ℝ (SectionCurl.Commutator.slice (G.tr (tensor F)) z.1) z.2 a = _
  rw [G.trace_chart hz.1,h]
  simp [Matrix.one_apply,G.form_derivative hF hz,Chart.formD_apply ht]
  rfl

def KForm (z : ℝ × X) : Form X := G.n z • G.P.second z

theorem KForm_smooth : ContDiffOn ℝ ∞ G.KForm C := G.n_smooth.smul G.second_smooth

theorem K_tensor : G.K = tensor G.KForm := by
  funext y
  apply SectionCurl.Commutator.tensor_eq (F := G.K) (z := y)
  intro v w
  rw [K,G.P.K_apply]
  rfl

theorem tr_K_derivative (hz : z ∈ C) (he : Observer.OrthoFrame (G.γ z).toBilinForm e)
    (a : X) :
    oneFormEquiv X (dP (G.tr G.K) z) a =
      ∑ i, bilinear (G.spatial G.K hz.1 z.2 a) (e i) (e i) := by
  rw [G.K_tensor]
  exact G.trace_derivative G.KForm_smooth hz he a

theorem τ_derivative (hz : z ∈ C) (he : Observer.OrthoFrame (G.γ z).toBilinForm e)
    (a : X) :
    oneFormEquiv X (G.w z) a =
      ∑ i, bilinear (G.spatial G.χ hz.1 z.2 a) (e i) (e i) :=
  G.trace_derivative G.second_smooth hz he a

theorem curlTrace_eq (hz : z ∈ C) (he : Observer.OrthoFrame (G.γ z).toBilinForm e) (v : X) :
    G.curlTrace G.K hz e v = G.divergence G.K hz.1 z.2 e v -
      oneFormEquiv X (dP (G.tr G.K) z) v := by
  rw [curlTrace,Finset.sum_sub_distrib,G.tr_K_derivative hz he]
  rfl

end Curvature.Optical.Hodge.Geometry
