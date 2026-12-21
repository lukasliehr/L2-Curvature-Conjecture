import Curvature.Graph.FirstJets.Paths

/-!
# Comparing the extended charts with the normal product

On the entire enlarged spatial domains the wave charts of the
construction are isometries of the larger product. Restrict its time
variable, retaining those same enlarged label domains. Thus the
calculation also holds at either face of the shorter closed strip.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Matrix.Norms.L2Operator Real
noncomputable section

namespace Curvature.Graph.FirstJets
open Sobolev (axis)
open Einstein (point spacetime spacePart Sym Mat admissible)
open RicciCoordinates (form)

open WaveAtlas (Layout Input)
open WaveAtlas.Construction (Plan Output)
open Einstein.Iteration (openSlab isOpen_openSlab)
local notation "I" => 𝓘(ℝ,X)
variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace X Y]
    [IsManifold I ∞ Y] [T2Space Y] [SecondCountableTopology Y]
    [ConnectedSpace Y] [NoncompactSpace Y]
    {r R Λ M : ℝ} {N₀ : ℕ} {L : Layout Y r R N₀}
    {A : Type*} {B : ℕ → ℝ} {P₀ : Input L A Λ M B} {Z : Plan L Λ M}
    (O : Output Z P₀) (α : A) (i : Strip.Index Z) {t : ℝ} {x : X} {p : Slope}

open scoped Curvature.NormalFoliation
open NormalFoliation (box box_source box_target box_atlas)
local notation "A₄" => 𝓘(ℝ,ℝ × X)
local notation "D₄" => 𝓘(ℝ,Einstein.X)


def domain (Z : Plan L Λ M) (i : Strip.Index Z) : Set Param :=
  Ioo (-Z.c.a) Z.c.a ×ˢ (Labels.extended Z.selection i : Set X)

section
omit [T2Space Y] [SecondCountableTopology Y] [ConnectedSpace Y] [NoncompactSpace Y]

theorem domain_open : IsOpen (domain Z i) :=
  isOpen_Ioo.prod (Labels.extended Z.selection i).isOpen

theorem mem_domain (ht : t ∈ Strip.times Z) (hx : x ∈ Labels.extended Z.selection i) :
    (t,x) ∈ domain Z i := ⟨Strip.time_mem Z ht,hx⟩

theorem domain_flow : domain Z i ⊆ Einstein.NormalFlow.box Z.c.T univ := by
  intro z hz
  exact ⟨Ioo_subset_Ioo (by linarith [Z.c.a_pos,Z.c.twice_lt] : -Z.c.T ≤ -Z.c.a)
    (by linarith [Z.c.a_pos,Z.c.twice_lt]) hz.1,trivial⟩

end

def ν := (O.charts α).d.lapseIn (Labels.label Z.selection i)
def baseMetric := (O.charts α).d.spatialIn (Labels.label Z.selection i)
def coefficients := Curvature.Atlas.coefficients
  (box Z.params.origin (Labels.label Z.selection i)) (O.charts α).d.metric

private def extended (q : Z.params.interval × Y) :=
  O.W.extended Z.D α (Strip.key Z i) (WaveAtlas.WaveChart.widen Z.params Y q)

private theorem extended_pull {q : Z.params.interval × Y}
    (hq : q.2 ∈ Z.D.domain (Strip.key Z i)) (u v : TangentSpace A₄ q) :
    (O.charts α).d.metric q u v = Strip.metric O α i (extended O α i q)
      (mvfderiv A₄ (extended O α i) q u) (mvfderiv A₄ (extended O α i) q v) := by
  let m := WaveAtlas.WaveChart.widen Z.params Y
  let F := O.W.extended Z.D α (Strip.key Z i)
  have he : m q ∈ F.source := (O.W.source_eq Z.D α (Strip.key Z i)).ge hq
  have hd : MDifferentiableAt A₄ D₄ F (m q) := ((Z.D.chart_smooth O.W.Q Z.c.a_pos α
    (Strip.key Z i)).contMDiffAt (F.open_source.mem_nhds he)).mdifferentiableAt (by simp)
  have hh (w : TangentSpace A₄ q) :
      mvfderiv A₄ (extended O α i) q w = mvfderiv A₄ F (m q) w := by
    have H := mfderiv_comp_apply q hd (WaveAtlas.WaveChart.widen_smooth.mdifferentiable
      (by simp) q) w
    exact H.trans (congrArg (mvfderiv A₄ F (m q))
      (DFunLike.congr_fun (WaveAtlas.WaveChart.widen_deriv q) w))
  rw [hh,hh]
  refine Eq.trans ?_ (O.W.represents Z.D α (Strip.key Z i) (m q) hq u v)
  rw [NormalFoliation.Data.metric_apply,NormalFoliation.Data.metric_apply]
  erw [(O.charts α).metric_restrict q.1 q.1.property,
    (O.charts α).lapse_restrict q.1 q.1.property]
  rfl

private theorem extended_smooth {q : Z.params.interval × Y}
    (hq : q.2 ∈ Z.D.domain (Strip.key Z i)) :
    ContMDiffAt A₄ D₄ ∞ (extended O α i) q := by
  let F := O.W.extended Z.D α (Strip.key Z i)
  let m := WaveAtlas.WaveChart.widen Z.params Y
  have he : m q ∈ F.source := (O.W.source_eq Z.D α (Strip.key Z i)).ge hq
  exact ((Z.D.chart_smooth O.W.Q Z.c.a_pos α (Strip.key Z i)).contMDiffAt
    (F.open_source.mem_nhds he)).comp q (WaveAtlas.WaveChart.widen_smooth q)

omit [T2Space Y] [SecondCountableTopology Y] [ConnectedSpace Y] [NoncompactSpace Y] in
private theorem box_in_domain {z : Param} (hz : z ∈ domain Z i) :
    z ∈ (box Z.params.origin (Labels.label Z.selection i)).target := by
  rw [box_target]
  exact ⟨hz.1,Labels.extended_target Z.selection i hz.2⟩

private theorem read {z : Param} (hz : z ∈ domain Z i) :
    let c := box Z.params.origin (Labels.label Z.selection i)
    (c.symm z).2 ∈ Z.D.domain (Strip.key Z i) ∧ extended O α i (c.symm z) = Strip.path O α i z := by
  intro c
  have he : ((c.symm z).1.val,Labels.label Z.selection i (c.symm z).2) = z :=
    c.right_inv (box_in_domain i hz)
  have hs : (c.symm z).2 ∈ Z.D.domain (Strip.key Z i) := Strip.source Z i hz.2
  refine ⟨hs,?_⟩
  rw [extended,WaveAtlas.Construction.Family.extended,
    Z.D.chart_apply O.W.Q Z.c.a_pos α (Strip.key Z i) _ hs,Strip.same_label]
  exact congrArg (Strip.path O α i) he

theorem block :
    NormalFoliation.Block (domain Z i) (ν O α i) (baseMetric O α i) (coefficients O α i) := by
  have h := (O.charts α).d.block Z.params.origin (Labels.label_atlas Z.selection i)
  have hs : domain Z i ⊆ (Z.params.interval : Set ℝ) ×ˢ (Labels.label Z.selection i).target :=
    fun z hz => ⟨hz.1,Labels.extended_target Z.selection i hz.2⟩
  exact ⟨h.ambient.mono (domain_open i) hs,h.lapse.mono hs,fun _ hz => h.positive _ (hs hz),
    h.spatial.mono hs,fun _ hz => h.spacelike _ (hs hz),fun _ hz => h.block _ (hs hz)⟩

theorem pullback :
    Chart.MetricPullbackOn (Strip.path O α i)
      (Curvature.Atlas.coefficients (box Z.params.origin (Labels.label Z.selection i))
        (O.collar α).d.metric)
      (Strip.metric O α i) (domain Z i) (domain Z i) (openSlab (2*Z.c.T)) := by
  refine ⟨(block O α i).ambient,metric_on O α i,
    (Strip.path_smooth O α i).mono (domain_flow i),(domain_open i).uniqueDiffOn,Subset.rfl,
    fun z hz => path_mem_open O α i (domain_flow i hz).1 z.2,?_,?_⟩
  · rw [spacetime.toLinearEquiv.finrank_eq]
  intro z hz u v
  let c := box Z.params.origin (Labels.label Z.selection i)
  have hc := box_atlas Z.params.origin (Labels.label_atlas Z.selection i)
  obtain ⟨hs,he⟩ := read O α i hz
  have hh : extended O α i ∘ c.symm =ᶠ[𝓝 z] Strip.path O α i :=
    ((domain_open i).eventually_mem hz).mono fun _ hy => (read O α i hy).2
  have hd := mfderiv_comp z ((extended_smooth O α i hs).mdifferentiableAt (by simp))
    ((contMDiffAt_symm_of_mem_maximalAtlas hc (box_in_domain i hz)).mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv,hh.fderiv_eq] at hd
  rw [hd,← he]
  exact extended_pull O α i hs _ _

end Curvature.Graph.FirstJets
