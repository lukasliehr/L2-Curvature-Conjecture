import Curvature.WaveAtlas.WaveChart.Wave

/-!
# Ball charts and the restricted end

The chart images of `st:a15-collar:wave` come from the original
filled solutions with the assigned translations. Restriction changes
neither the image of a label nor its displacement.
-/

open Filter MeasureTheory Metric Module Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Real Matrix.Norms.L2Operator
open scoped Curvature.NormalFoliation
open TopologicalSpace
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

namespace WaveChart

variable {p : CollarParameters} {Y : Type*} [TopologicalSpace Y] [ChartedSpace X Y]
    [IsManifold S ∞ Y] [T2Space Y] [SecondCountableTopology Y] [ConnectedSpace Y]
    [NoncompactSpace Y] {R Λ M T J : ℝ} {N : ℕ} {L : Layout Y p.r R N}
    {E : Layout Y p.r p.R p.N} {A : Type*} {B : ℕ → ℝ} {P : Input L A Λ M B}
    {C : Cutoffs L} {Q : PatchFamily P C T J} {α : A}

variable (D : Assignments L E) (H : Q.Product p.a p.a_mem.1 α)
    (hT : 2*p.a < T) (hc : Flow.c Λ*T ≤ p.r/32) (hR : p.R' = p.R+6)

omit [IsManifold S ∞ Y] [T2Space Y] [SecondCountableTopology Y] [ConnectedSpace Y]
    [NoncompactSpace Y] in
theorem end_domain (hR : p.R' = p.R+6) : E.endPatch p.R' = D.domain none := by
  rw [hR]
  rfl

def ballMap (D : Assignments L E) (H : Q.Product p.a p.a_mem.1 α)
    (hT : 2*p.a < T) (hc : Flow.c Λ*T ≤ p.r/32) (i : p.Local) :=
  entryMap D H (some i) (E.inner_open i) hT hc (D.inner_subset i)

def endMap (D : Assignments L E) (H : Q.Product p.a p.a_mem.1 α)
    (hT : 2*p.a < T) (hc : Flow.c Λ*T ≤ p.r/32) (hR : p.R' = p.R+6) :=
  entryMap D H none (E.endPatch_open p.R') hT hc (end_domain D hR).le

theorem ball_labels (i : p.Local) (q : p.interval × Y) (hq : q ∈ (ballMap D H hT hc i).e.source) :
    (ballMap D H hT hc i).y q = D.Ymap Q α (some i) (q.1.val,E.chart i q.2) :=
  coordinate_label D Q α (some i) (E.inner_open i) (D.inner_subset i) q
    (((ballMap D H hT hc i).source.le hq).2)

theorem end_labels (q : p.interval × Y) (hq : q ∈ (endMap D H hT hc hR).e.source) :
    (endMap D H hT hc hR).y q = D.Ymap Q α none (q.1.val,E.Φ q.2) :=
  coordinate_label D Q α none (E.endPatch_open p.R') (end_domain D hR).le q
    (((endMap D H hT hc hR).source.le hq).2)

theorem ball_image (i : p.Local) (q : p.interval × Y) (hq : q ∈ (ballMap D H hT hc i).e.source) :
    (ballMap D H hT hc i).y q ∈ ball (0:X) (2*p.r) := by
  have hh : q.2 ∈ E.inner i := ((ballMap D H hT hc i).source.le hq).2
  rw [ball_labels D H hT hc i q hq]
  exact ball_subset_ball (by linarith [p.r_mem.1] : 9*p.r/8 ≤ 2*p.r)
    (D.inner_image Q hT hc α (sub p q.1.property) i ⟨E.chart i q.2,hh.2,rfl⟩)

theorem end_drift (s : p.interval) {x : Y} (hx : x ∈ E.endPatch p.R') :
    ‖(endMap D H hT hc hR).y (s,x) - E.Φ x‖ ≤ p.R'/2 := by
  have hq : (s,x) ∈ (endMap D H hT hc hR).e.source :=
    (endMap D H hT hc hR).source.ge ⟨trivial,hx⟩
  erw [end_labels D H hT hc hR (s,x) hq]
  exact (D.drift Q hT hc α none (sub p s.property) (E.Φ x)).1.le.trans
    (by linarith [p.R_ge,p.r_mem.2,p.end_ge])

theorem end_target (s : p.interval) :
    MapsTo (point s.val) (exterior (2*p.R')) (endMap D H hT hc hR).target := by
  intro y hy
  have hy' : y ∈ exterior (p.R+6+1) := by
    change p.R+6+1 < ‖y‖
    linarith [show 2*p.R' < ‖y‖ from hy,p.R_ge]
  let e := D.chart Q p.a p.a_mem.1 α none
  have hm : point s.val y ∈ e.target := D.end_target Q p.a_mem.1 hT hc α (sub p s.property) hy'
  obtain ⟨q,hq,he⟩ := e.surjOn hm
  let z : p.interval × Y := (s,q.2)
  have hz : widen p Y z = q := by
    refine Prod.ext (Subtype.ext ?_) rfl
    have hh := D.chart_time Q p.a_mem.1 α none q
    rw [show D.chart Q p.a p.a_mem.1 α none q = _ from he,Einstein.point_time] at hh
    exact hh
  have hq' : q.2 ∈ D.domain none := (D.chart_source Q p.a_mem.1 hT α none).le hq
  let w := endMap D H hT hc hR
  have hw : z ∈ w.e.source := w.source.ge ⟨trivial,(end_domain D hR).ge hq'⟩
  have hw' : w.e z = spacetime.symm (point s.val y) := by
    change spacetime.symm (e (widen p Y z)) = _
    rw [hz,he]
  change spacetime.symm (point s.val y) ∈ w.e.target
  rw [← hw']
  exact w.e.map_source hw

theorem consistent {i j : p.Local} (he : (E.chart i).EqOnSource (E.chart j)) :
    (ballMap D H hT hc i).e.EqOnSource (ballMap D H hT hc j).e := by
  have hm : E.inner i = E.inner j := by
    ext x
    exact ⟨fun h => ⟨he.1.le h.1,by rw [mem_preimage,← he.eqOn h.1]; exact h.2⟩,
      fun h => ⟨he.1.ge h.1,by rw [mem_preimage,he.eqOn (he.1.ge h.1)]; exact h.2⟩⟩
  refine ⟨by rw [(ballMap D H hT hc i).source,(ballMap D H hT hc j).source,hm],?_⟩
  intro q hq
  have hx : q.2 ∈ E.inner i := ((ballMap D H hT hc i).source.le hq).2
  have hp : widen p Y q ∈ (D.chart Q p.a p.a_mem.1 α (some i)).source :=
    (D.chart_source Q p.a_mem.1 hT α (some i)).ge (D.inner_subset _ hx)
  exact congrArg spacetime.symm ((D.chart_same Q p.a_mem.1 hT α he).eqOn hp)

end WaveChart
end Curvature.WaveAtlas
