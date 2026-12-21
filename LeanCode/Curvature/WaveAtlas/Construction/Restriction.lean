import Curvature.WaveAtlas.Construction.Output
import Curvature.WaveAtlas.Construction.Extension
import Curvature.WaveAtlas.WaveChart.Restriction

/-!
# Agreement of the collar and its larger charts

The asserted extensions are the original wave maps on the smaller
domains. Both metrics are actual inverse-chart coefficients there.
The single radial end cutoff and the full end packet are preserved.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold Module
open scoped ENNReal ContDiff Topology Manifold Matrix.Norms.L2Operator Curvature.NormalFoliation
noncomputable section

namespace Curvature.WaveAtlas.Construction

open Harmonic (X)
open Einstein (point spacetime spacePart)
open Weighted (exterior)
local notation "S₃" => 𝓘(ℝ,X)
variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace X Y]
    [IsManifold S₃ ∞ Y] [T2Space Y] [SecondCountableTopology Y]
    [ConnectedSpace Y] [NoncompactSpace Y]
    {r R Λ M : ℝ} {N : ℕ} {L : Layout Y r R N}
    {A : Type*} {B : ℕ → ℝ} {P : Input L A Λ M B} {Z : Plan L Λ M}

namespace Output
variable (O : Output Z P) (α : A)

theorem local_extends (i : Z.params.Local) (q : Z.params.interval × Y)
    (hq : q ∈ ((O.collar α).wave i).e.source) :
    let p := WaveChart.widen Z.params Y q
    p ∈ O.W.source Z.D α (some i) ∧
    O.W.extended Z.D α (some i) p = spacetime (((O.collar α).wave i).e q) := by
  intro p
  have hx : q.2 ∈ Z.E.inner i := (((O.collar α).wave i).mem_source q).mp hq
  have hm : p.2 ∈ Z.D.domain (some i) := Z.D.inner_subset i hx
  refine ⟨(O.W.source_eq Z.D α (some i)).symm.le hm,?_⟩
  rw [Family.extended,Z.D.chart_apply O.W.Q Z.c.a_pos α (some i) p hm]
  change point q.1.val (Z.D.Ymap O.W.Q α (some i) (q.1.val,Z.E.chart i q.2)) =
    point (((O.collar α).wave i).e q).1 (((O.collar α).wave i).e q).2
  rw [((O.collar α).wave i).time q hq]
  exact congrArg (point q.1.val) ((O.charts α).local_labels i q hq).symm

theorem end_extends (q : Z.params.interval × Y)
    (hq : q ∈ (O.collar α).globalWave.e.source) :
    let p := WaveChart.widen Z.params Y q
    p ∈ O.W.source Z.D α none ∧
    O.W.extended Z.D α none p = spacetime ((O.collar α).globalWave.e q) := by
  intro p
  have hm : p.2 ∈ Z.D.domain none := ((O.collar α).globalWave.mem_source q).mp hq
  refine ⟨(O.W.source_eq Z.D α none).symm.le hm,?_⟩
  rw [Family.extended,Z.D.chart_apply O.W.Q Z.c.a_pos α none p hm]
  change point q.1.val (Z.D.Ymap O.W.Q α none (q.1.val,Z.E.Φ q.2)) =
    point ((O.collar α).globalWave.e q).1 ((O.collar α).globalWave.e q).2
  rw [(O.collar α).globalWave.time q hq]
  exact congrArg (point q.1.val) ((O.charts α).global_labels q hq).symm

theorem local_metric (i : Z.params.Local) :
    EqOn ((O.collar α).wave i).G (Z.D.G O.W.Q α (some i)) ((O.collar α).wave i).target :=
  (O.charts α).local_metric i

theorem end_metric :
    EqOn (O.collar α).globalWave.G (O.W.Q.G α none) (O.collar α).globalWave.target := by
  rw [← Z.D.end_metric O.W.Q α]
  exact (O.charts α).global_agrees

theorem bounds (k : Z.D.Label) {t : ℝ} (ht : t ∈ Ioo (-(2*Z.params.a)) (2*Z.params.a))
    (x : X) :
    ‖Z.D.Ymap O.W.Q α k (t,x) - x‖ ≤ Z.params.Λ * |t| ∧
    ‖Z.D.Xmap O.W.Q α k (t,x) - x‖ ≤ Z.params.Λ * |t| ∧
    ‖fderiv ℝ (Z.D.Ymap O.W.Q α k) (t,x)‖ ≤ Z.params.Λ ∧
    ‖fderiv ℝ (Z.D.Xmap O.W.Q α k) (t,x)‖ ≤ Z.params.Λ :=
  O.W.maps Z.D α k ht x

theorem high (i : Z.params.Local) {p : ℕ} (hp : 1 ≤ p) {t : ℝ}
    (ht : t ∈ Ioo (-Z.params.a) Z.params.a) (x : X) :
    ‖JetBounds.entries p (Z.D.G O.W.Q α (some i)) (point t x)‖ ≤ Z.c.jet B p :=
  O.W.high Z.D α (some i) hp ht x

end Output

omit [IsManifold S₃ ∞ Y] [T2Space Y] [SecondCountableTopology Y] [ConnectedSpace Y]
  [NoncompactSpace Y] in
theorem radial (L : Layout Y r R N) :
    ContDiff ℝ ∞ (L.cutoffs.χ none) ∧
    (∀ x, L.cutoffs.χ none x ∈ Icc (0:ℝ) 1) ∧
    (∀ x y, ‖x‖ = ‖y‖ → L.cutoffs.χ none x = L.cutoffs.χ none y) ∧
    (∀ x, ‖x‖ ≤ R+r/8 → L.cutoffs.χ none x = 0) ∧
    ∀ x ∈ (exterior (R+2) : Set X), L.cutoffs.χ none x = 1 := by
  refine ⟨L.cutoffs.smooth none,L.cutoffs.range none,L.cutoffs.radial,L.cutoffs.zero,fun x hx => ?_⟩
  apply L.cutoffs.one
  change R+r/4 < ‖x‖
  linarith [L.r_mem.2,show R+2 < ‖x‖ from hx]

theorem outside (P : Input L A Λ M B) (α : A) (x : X) (hx : x ∉ (exterior R : Set X)) :
    First P α none x = 1 ∧ Second P α none x = 0 :=
  L.cutoffs.outside _ _ none hx

end Curvature.WaveAtlas.Construction
