import Curvature.WaveAtlas.Collar.WaveMap
import Curvature.WaveAtlas.Atlas
import Curvature.Weighted.WeakCalculus.Classical

/-!
# The hypotheses of a mixed wave collar

Definition `st:graph-a:setting`, fields (W1) through (W4). A core
list may repeat a chart. The finite selection counts distinct charts
on their actual domains, and the wave-map witnesses respect that
same equality. The independent end chart has the larger source in
the original labels and the smaller domain for metric estimates.
-/

open Filter MeasureTheory Metric Module Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Matrix.Norms.L2Operator
open scoped Curvature.NormalFoliation
noncomputable section

namespace Curvature.WaveAtlas

open Harmonic (X)
open Weighted (exterior)
open NormalFoliation (Data)
open Einstein (point spacetime)
local notation "S" => 𝓘(ℝ,X)
local notation "A" => 𝓘(ℝ,ℝ × X)
local notation "R₁" => 𝓘(ℝ,ℝ)
local notation "Q₄" => 𝓘(ℝ,Einstein.X)


open CollarProduct (clock secondLength)

structure Selection (p : CollarParameters) {Y : Type*} [TopologicalSpace Y] [ChartedSpace X Y]
    (L : Layout Y p.r p.R p.N) where
  chosen : Finset p.Local
  card : chosen.card = p.Nstar
  distinct : ∀ i ∈ chosen, ∀ j ∈ chosen, (L.chart i).EqOnSource (L.chart j) → i = j
  cores : ∀ i, ∃ j ∈ chosen, (L.chart j).EqOnSource (L.φ i)
  centers : ∀ z, Sum.inr z ∈ chosen →
    (∃ i, (L.translated z).EqOnSource (L.φ i)) ∨ ‖z.val‖ ≤ 3*p.R'+2*p.r
  cover : L.endPatch (3*p.R') ∪ (⋃ i ∈ chosen, L.inner i) = univ

structure Collar (p : CollarParameters) (D : MaximalData) where
  L : Layout D.M p.r p.R p.N
  controlled : L.Controlled D.g p.Λ
  mixed : L.MixedBound D.g D.k p.M
  d : Data (E := X) p.interval D.M
  vacuum : d.smooth.Vacuum
  clock_wave : ∀ q, d.smooth.wave clock q = 0
  initial_lapse : ∀ x, d.n (0,x) = 1
  initial_metric : d.h 0 = D.g
  initial_second : d.second 0 = D.k
  lapse : ∀ q, d.lapseValue q ∈ Icc p.Λ⁻¹ p.Λ
  second : ∀ s : p.interval, ∀ x, secondLength d s x ≤ p.Λ
  comparison : ∀ s : p.interval, ∀ x, ∀ v : TangentSpace S x,
    Real.exp (-(p.Λ * |s.val|)) * D.g x v v ≤ d.h s x v v ∧
    d.h s x v v ≤ Real.exp (p.Λ * |s.val|) * D.g x v v
  wave : ∀ i : p.Local, WaveMap d (L.chart i) (L.inner i)
  agrees : ∀ i j, (L.chart i).EqOnSource (L.chart j) → (wave i).e.EqOnSource (wave j).e
  local_image : ∀ i, ∀ q ∈ (wave i).e.source, (wave i).y q ∈ ball (0:X) (2*p.r)
  local_region : ∀ i, MapsTo (wave i).G (wave i).target (Einstein.canonicalSet p.Λ)
  globalWave : WaveMap d L.Φ (L.endPatch p.R')
  end_image : ∀ s : p.interval, MapsTo (point s.val) (exterior (2*p.R')) globalWave.target
  end_metric : ∀ s : p.interval, globalWave.endSize s.val ≤ ENNReal.ofReal p.Λ
  end_region : ∀ s : p.interval, ∀ y ∈ (exterior (2*p.R') : Set X),
    globalWave.G (point s.val y) ∈ Einstein.canonicalSet p.Λ
  selection : Selection p L
  displacement : ∀ s : p.interval, ∀ x ∈ L.endPatch p.R',
    ‖globalWave.y (s,x) - L.Φ x‖ ≤ p.R'/2

namespace Collar

variable {p : CollarParameters} {D : MaximalData} (C : Collar p D)

def atlas : Atlas D p.r p.R p.N p.Λ := ⟨C.L,C.controlled⟩

theorem end_mem (s : p.interval) :
    Weighted.MemWeighted (exterior (2*p.R')) 2 (-1/2) (C.globalWave.deviation s.val) :=
  ⟨Weighted.classical_localSobolev
      ((C.globalWave.deviation_smooth s.val (C.end_image s)).of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)),
    (C.end_metric s).trans_lt ENNReal.ofReal_lt_top⟩

theorem consistent {i j : p.Local} (he : (C.L.chart i).EqOnSource (C.L.chart j))
    (s : p.interval) {x : D.M} (hx : x ∈ C.L.inner i) :
    (C.wave i).y (s,x) = (C.wave j).y (s,x) :=
  congrArg Prod.snd ((C.agrees i j he).eqOn ((C.wave i).mem_source (s,x) |>.mpr hx))

theorem end_drift (s : p.interval) {ξ : X} (hξ : ξ ∈ exterior p.R') :
    ‖C.globalWave.Y (s.val,ξ) - ξ‖ ≤ p.R'/2 := by
  have ht : ξ ∈ C.L.Φ.target := by
    rw [C.L.end_target]
    exact lt_trans (show p.R < p.R' by linarith [p.end_ge]) hξ
  have he := C.L.Φ.right_inv ht
  have hh := C.displacement s (C.L.Φ.symm ξ) ⟨C.L.Φ.map_target ht,by rwa [mem_preimage,he]⟩
  rw [he] at hh
  rw [C.globalWave.label_apply]
  exact hh

end Collar
end Curvature.WaveAtlas
