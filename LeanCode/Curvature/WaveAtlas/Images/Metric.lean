import Curvature.WaveAtlas.Images.Charts

/-!
# The translated component formula in the product

The shifted chart has the original differential on its source.
Consequently the metric is expressed by the translated patch
field, without using any field equation outside the given slab.
-/

open Filter MeasureTheory Metric Module Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Real Matrix.Norms.L2Operator
open scoped Curvature.NormalFoliation
noncomputable section

namespace Curvature.WaveAtlas.Assignments

open Harmonic (X)
open Einstein (point spacePart)
local notation "S" => 𝓘(ℝ,X)
local notation "A₄" => 𝓘(ℝ,ℝ × X)
local notation "D₄" => 𝓘(ℝ,Einstein.X)

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace X Y]
    [IsManifold S ∞ Y] [T2Space Y] [SecondCountableTopology Y]
    [ConnectedSpace Y] [NoncompactSpace Y]
    {r R H Λ M T J a t : ℝ} {N N₁ : ℕ} {L : Layout Y r R N} {E : Layout Y r H N₁}
    {A : Type*} {B : ℕ → ℝ} {P : Input L A Λ M B} {C : Cutoffs L}
    (D : Assignments L E) (Q : PatchFamily P C T J) (ha : 0 < a) (hT : 2*a < T)
    (hc : Flow.c Λ*T ≤ r/32) (α : A) (k : D.Label)

include hT in
theorem chart_derivative (p : OpenSlab a Y) (hp : p.2 ∈ D.domain k) :
    mvfderiv A₄ (D.chart Q a ha α k) p =
      mvfderiv A₄ (Q.chart a ha α (D.patch k)) p := by
  have hh : p ∈ (Q.chart a ha α (D.patch k)).source :=
    (Q.chart_source ha hT _ _).symm.le (D.domain_sub k hp)
  have hd := ((Q.chart_smooth ha α (D.patch k)).contMDiffAt
    ((Q.chart a ha α (D.patch k)).open_source.mem_nhds hh)).mdifferentiableAt (by simp)
  have he : ⇑(D.chart Q a ha α k) =
      fun z => Q.chart a ha α (D.patch k) z - point 0 (D.center k) := rfl
  rw [he,mvfderiv_fun_sub hd mdifferentiableAt_const,mvfderiv_const,sub_zero]

variable {g : BilinearField A₄ (OpenSlab a Y)}

include hT in
theorem pull (hG : Q.Representation a ha α g) (p : OpenSlab a Y) (hp : p.2 ∈ D.domain k)
    (u v : TangentSpace A₄ p) :
    g p u v = Einstein.metric (D.G Q α k) (D.chart Q a ha α k p)
      (mvfderiv A₄ (D.chart Q a ha α k) p u) (mvfderiv A₄ (D.chart Q a ha α k) p v) := by
  rw [D.chart_derivative Q ha hT α k p hp,hG.pull (D.patch k) p (D.domain_sub k hp) u v]
  have he : D.G Q α k (D.chart Q a ha α k p) =
      Q.G α (D.patch k) (Q.chart a ha α (D.patch k) p) := by
    rw [G,D.chart_sub,sub_add_cancel]
  exact congrArg (fun z : Einstein.Sym 4 => RicciCoordinates.form z.val
    (mvfderiv A₄ (Q.chart a ha α (D.patch k)) p u)
    (mvfderiv A₄ (Q.chart a ha α (D.patch k)) p v)) he.symm

omit [IsManifold S ∞ Y] [T2Space Y] [SecondCountableTopology Y] [ConnectedSpace Y] [NoncompactSpace Y] in
theorem shift_time (z : Einstein.X) : (z + point 0 (D.center k)) 0 = z 0 := by
  rw [PiLp.add_apply,Einstein.point_time,add_zero]

theorem metric_smooth :
    ContDiffOn ℝ ∞ (D.G Q α k) (Einstein.Iteration.openSlab (2*T)) := by
  refine (Q.patch α (D.patch k)).smooth.comp (contDiffOn_id.add
    (contDiffOn_const (c := point 0 (D.center k)))) ?_
  intro z hz
  change (z+point 0 (D.center k)) 0 ∈ Ioo (-(2*T)) (2*T)
  rw [D.shift_time k]
  exact hz

theorem metric_region : MapsTo (D.G Q α k) (Einstein.Iteration.openSlab (2*T))
    (Einstein.canonicalSet (2*Λ)) := by
  intro z hz
  apply (Q.patch α (D.patch k)).region
  change (z+point 0 (D.center k)) 0 ∈ Ioo (-(2*T)) (2*T)
  rw [D.shift_time k]
  exact hz

include hT in
theorem target_slab {z : Einstein.X} (hz : z ∈ (D.chart Q a ha α k).target) :
    z ∈ Einstein.Iteration.openSlab (2*T) := by
  have ht := ((D.target_iff Q ha hT α k z).mp hz).1
  exact Ioo_subset_Ioo (by linarith : -(2*T) ≤ -(2*a)) (by linarith : 2*a ≤ 2*T) ht

include hc hT in
theorem target_stays {z : Einstein.X} (hz : z ∈ (D.chart Q a ha α k).target) :
    z + point 0 (D.center k) ∈ Einstein.NormalFlow.slab (2*T)
      (Domains.Ω r R (D.patch k)) := by
  obtain ⟨p,hp,rfl⟩ := (D.chart Q a ha α k).surjOn hz
  have hx : p.2 ∈ D.domain k := (D.chart_source Q ha hT α k).le hp
  have he := Q.chart_stays ha hT hc α (D.patch k) (D.domain_sub k hx)
  rw [D.chart_sub,sub_add_cancel]
  exact ⟨Ioo_subset_Ioo (by linarith [Q.time.1] : -(2*T) ≤ -T)
    (by linarith [Q.time.1] : T ≤ 2*T) he.1,he.2⟩

end Curvature.WaveAtlas.Assignments
