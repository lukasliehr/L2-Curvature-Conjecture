import Curvature.Optical.Hodge.Setting.Metric
import Curvature.Optical.Contraction

/-!
# Optical quantities in transported coordinates

For `st:hodge:setting`(3), put U = −u. Tensor slots on the section
are the actual parameter derivatives of the face chart. All traces
and contractions use the induced spatial metric.
-/

open Filter MeasureTheory Set Module Manifold IsManifold
open scoped ENNReal ContDiff Manifold Topology Real
noncomputable section

namespace Curvature.Optical.Hodge.Geometry

open ClosedData
open Sharp (X)
open Sharp.Frame (basis SlabField)
open Tensor (oneFormEquiv ofBilinear metricPair)
open Tensor.WeightedContractions (permute)

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {s : ℝ} (G : Geometry s E M) {t : ℝ} {z : ℝ × X}

local notation "D" => cylinder 0 s X
local notation "S" => 𝓘(ℝ,E)

abbrev dP := BroadFace.Chart.dP
def b (z : ℝ × X) := G.d.b (G.Φ z)
def delta (z : ℝ × X) := G.d.delta (G.Φ z)
def defect (z : ℝ × X) := G.d.defect (G.Φ z)

def kP : SlabField 0 2 := fun z =>
  ofBilinear ((G.d.k (G.Φ z)).compl₁₂ (G.Z z).toLinearMap (G.Z z).toLinearMap)

def kappa : SlabField 0 1 := fun z =>
  (oneFormEquiv X).symm (((G.d.k (G.Φ z)) (G.d.V (G.Φ z)).2).comp (G.Z z).toLinearMap)

def v := dP (Real.log ∘ G.n)
def kappaBar := G.kappa - G.v
def zeta := G.kappa + dP (Real.log ∘ G.b)

def χBar : SlabField 0 2 := fun z =>
  let ρ := chartAt E (G.x z)
  let Z := G.P.ZIn ρ z
  ofBilinear ((G.d.chiBarIn ρ (G.P.ΦIn ρ z)).bilinearComp Z Z).toBilinForm

def metric : SlabField 0 2 := fun z => ofBilinear (G.γ z).toBilinForm

def flat (z : ℝ × X) : X ≃ₗ[ℝ] Dual ℝ X :=
  if ht : z.1 ∈ Icc 0 s then (G.γ_metric ht).flat z.2
  else (G.γ_metric (show (0:ℝ) ∈ Icc 0 s from ⟨le_rfl,G.time.1.le⟩)).flat z.2

theorem flat_apply (hz : z ∈ D) (u v : X) : G.flat z u v = G.γ z u v := by
  rw [flat,dif_pos hz.1]
  rfl

theorem flat_symm (hz : z ∈ D) (u v : X) : G.flat z u v = G.flat z v u := by
  rw [G.flat_apply hz,G.flat_apply hz,G.P.γ_symm (G.on_face hz)]

def tr (H : SlabField 0 2) (z : ℝ × X) := SectionCurl.tau (G.flat z) (H z)
def τ := G.tr G.χ
def τBar := G.tr G.χBar
def h : SlabField 0 2 := fun z => G.χ z - ((1/2 : ℝ) * G.τ z) • G.metric z
def w := dP G.τ

def dot (H : SlabField 0 2) (f : SlabField 0 1) : SlabField 0 1 :=
  fun z => SectionCurl.dot (G.flat z) (H z) (f z)

def pair {r q : ℕ} (H F : SlabField r q) (z : ℝ × X) :=
  metricPair (G.flat z) r q (H z) (F z)

def length {r q : ℕ} (H : SlabField r q) (z : ℝ × X) :=
  Tensor.metricNorm (G.flat z) (H z)

/-- The chart derivatives of the two section vectors in the ambient model. -/
def columns (z : ℝ × X) := G.P.ZIn (chartAt E (G.x z)) z

def outgoing (z : ℝ × X) :=
  let ρ := chartAt E (G.x z)
  G.d.LIn ρ (G.P.ΦIn ρ z)

def incoming (z : ℝ × X) :=
  let ρ := chartAt E (G.x z)
  G.d.BIn ρ (G.P.ΦIn ρ z)

def curvature (z : ℝ × X) :=
  let ρ := chartAt E (G.x z)
  G.d.tensorIn ρ (G.P.ΦIn ρ z)

def ρ (z : ℝ × X) :=
  (1/4) * Bel.value (G.curvature z) (G.incoming z) (G.outgoing z) (G.incoming z) (G.outgoing z)

def β : SlabField 0 1 := fun z =>
  (oneFormEquiv X).symm ((1/2:ℝ) •
    ((Bel.firstPair (G.curvature z) (G.incoming z) (G.outgoing z)).flip
      (G.outgoing z)).comp (G.columns z).toLinearMap)

def α : SlabField 0 2 := fun z =>
  let F := permute (Equiv.swap (1 : Slot) 2) (G.curvature z)
  let B := Bel.firstPair F (G.outgoing z) (G.outgoing z)
  ofBilinear (B.compl₁₂ (G.columns z).toLinearMap (G.columns z).toLinearMap)

theorem β_apply (z : ℝ × X) (v : X) : oneFormEquiv X (G.β z) v =
    (1/2) * Bel.value (G.curvature z) (G.columns z v) (G.outgoing z)
      (G.incoming z) (G.outgoing z) := by
  rw [β,LinearEquiv.apply_symm_apply]
  rfl

theorem α_apply (hz : z ∈ D) (u v : X) :
    bilinear (G.α z) u v = Bel.value (G.curvature z) (G.outgoing z) (G.columns z u)
      (G.outgoing z) (G.columns z v) := by
  have hw : Bel.IsWeyl (G.d.flatIn (chart_mem_maximalAtlas (G.x z)) (G.mem hz)
      (mem_chart_source E (G.x z))) (G.curvature z) :=
    G.d.tensorIn_vacuum _ _ _
  rw [α,bilinear_ofBilinear]
  change Bel.value (permute (Equiv.swap (1 : Slot) 2) (G.curvature z))
    (G.columns z u) (G.columns z v) (G.outgoing z) (G.outgoing z) = _
  rw [Bel.value_permute]
  change Bel.value (G.curvature z) (G.columns z u) (G.outgoing z) (G.columns z v)
    (G.outgoing z) = _
  rw [hw.first,hw.second,neg_neg]

end Curvature.Optical.Hodge.Geometry
