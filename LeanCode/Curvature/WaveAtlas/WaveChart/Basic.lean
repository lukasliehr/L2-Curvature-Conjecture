import Curvature.WaveAtlas.Images
import Curvature.WaveAtlas.Collar.Basic
import Curvature.WaveAtlas.Compare

/-!
# Restricting the normal product and its wave charts

For `st:a15-collar:wave`, steps 2–4, record the induced product
and the actual wave charts at half the original width. The last
fields retain the agreement with the extended charts and metrics.
-/

open Filter MeasureTheory Metric Module Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Real Matrix.Norms.L2Operator
open scoped Curvature.NormalFoliation
noncomputable section

namespace Curvature.WaveAtlas
open Harmonic (X)
open Einstein (point spacetime spacePart metric Sym)
local notation "S" => 𝓘(ℝ,X)
local notation "A₄" => 𝓘(ℝ,ℝ × X)
local notation "D₄" => 𝓘(ℝ,Einstein.X)
open NormalFoliation (Data)
open Weighted (exterior)
local notation "R₁" => 𝓘(ℝ,ℝ)

variable {p : CollarParameters} {Y : Type*} [TopologicalSpace Y] [ChartedSpace X Y]
    [IsManifold S ∞ Y] [T2Space Y] [SecondCountableTopology Y] [ConnectedSpace Y]
    [NoncompactSpace Y] {R Λ M T J : ℝ} {N : ℕ} {L : Layout Y p.r R N}
    {E : Layout Y p.r p.R p.N} {A : Type*} {B : ℕ → ℝ} {P : Input L A Λ M B}
    {C : Cutoffs L} {Q : PatchFamily P C T J} {α : A}

structure WaveChart (D : Assignments L E) (H : Q.Product p.a p.a_mem.1 α) where
  d : Data (E := X) p.interval Y
  vacuum : d.smooth.Vacuum
  clock_wave : ∀ q, d.smooth.wave (CollarProduct.clock (p := p) (D := P.datum α)) q = 0
  initial_lapse : ∀ x, d.n (0,x) = 1
  initial_metric : d.h 0 = P.g α
  initial_second : d.second 0 = P.k α
  lapse : ∀ q, d.lapseValue q ∈ Icc p.Λ⁻¹ p.Λ
  second : ∀ s : p.interval, ∀ x,
    CollarProduct.secondLength (p := p) (D := P.datum α) d s x ≤ p.Λ
  comparison : ∀ s : p.interval, ∀ x, ∀ v : TangentSpace S x,
    Real.exp (-(p.Λ * |s.val|)) * P.g α x v v ≤ d.h s x v v ∧
    d.h s x v v ≤ Real.exp (p.Λ * |s.val|) * P.g α x v v
  wave : ∀ i : p.Local, WaveMap (p := p) (D := P.datum α) d (E.chart i) (E.inner i)
  agrees : ∀ i j, (E.chart i).EqOnSource (E.chart j) → (wave i).e.EqOnSource (wave j).e
  local_image : ∀ i, ∀ q ∈ (wave i).e.source, (wave i).y q ∈ ball (0:X) (2*p.r)
  local_region : ∀ i, MapsTo (wave i).G (wave i).target (Einstein.canonicalSet p.Λ)
  globalWave : WaveMap (p := p) (D := P.datum α) d E.Φ (E.endPatch p.R')
  end_image : ∀ s : p.interval, MapsTo (point s.val) (exterior (2*p.R')) globalWave.target
  end_region : ∀ s : p.interval, ∀ y ∈ (exterior (2*p.R') : Set X),
    globalWave.G (point s.val y) ∈ Einstein.canonicalSet p.Λ
  displacement : ∀ s : p.interval, ∀ x ∈ E.endPatch p.R',
    ‖globalWave.y (s,x) - E.Φ x‖ ≤ p.R'/2
  local_metric : ∀ i, EqOn (wave i).G (D.G Q α (some i)) (wave i).target
  global_metric : ∀ s : p.interval, ∀ y ∈ (exterior (2*p.R') : Set X),
    globalWave.G (point s.val y) = D.G Q α none (point s.val y)
  global_agrees : EqOn globalWave.G (D.G Q α none) globalWave.target
  local_labels : ∀ i, ∀ q ∈ (wave i).e.source,
    (wave i).y q = D.Ymap Q α (some i) (q.1.val,E.chart i q.2)
  global_labels : ∀ q ∈ globalWave.e.source,
    globalWave.y q = D.Ymap Q α none (q.1.val,E.Φ q.2)
  metric_restrict : ∀ s ∈ p.interval, d.h s = H.d.h s
  lapse_restrict : ∀ s ∈ p.interval, ∀ x, d.n (s,x) = H.d.n (s,x)

end Curvature.WaveAtlas
