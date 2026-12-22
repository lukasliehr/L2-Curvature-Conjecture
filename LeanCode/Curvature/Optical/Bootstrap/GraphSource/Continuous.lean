import Curvature.Optical.Bootstrap.GraphSource.Trace
import Curvature.Optical.Bootstrap.GraphSource.Paths
import Curvature.Optical.Bootstrap.Defect
import Curvature.Optical.Massive.Correction.Bilinear.Lapse
import Curvature.Optical.Massive.Rows.First

/-!
# Continuity of the first-block inputs

For `st:fd113-1:graph-source` read the ordinary covector in the
transported frame. Each change of basis is a finite sum of
bounded continuous multipliers. The lapse is handled the same way.
-/

open Filter MeasureTheory Set Module
open scoped ENNReal ContDiff Topology InnerProductSpace Real
noncomputable section

namespace Curvature.Optical.Bootstrap.GraphSource

open Sharp (X Cutoff time slab)
open Sharp.Frame (ListSpace basis)
open Massive (W₁ Covector ScalarPair)
open Sobolev (L2Class Hs)
open Sobolev.VectorDistribution (complexInjection L1Loc Test)
open Heat (Profiles)
open Heat.Parameter (Time)

variable {C : Cutoff} {p : Profiles} {K₀ h η s t : ℝ} (A : SmallFace C p K₀ h η s)

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1536
set_option maxHeartbeats 600000

open Tensor (oneFormEquiv)
open CutTrace (betaBar sigma)

theorem beta_row (i : Fin 2) (z : PlaneEvent) :
    betaBar A.setting i z = ∑ j, CutTrace.entry A.setting i j z *
      oneFormEquiv X (A.B.betaBar A.z z) (basis j) := by
  have he := congrArg (oneFormEquiv X (A.B.betaBar A.z z))
    (Sobolev.sum_coord_axis (A.setting.e z.1 z.2 i))
  have hb (j : Fin 2) : Sobolev.axis j = basis j := by simp [basis,Sobolev.axis]
  simp only [map_sum,map_smul,smul_eq_mul,hb] at he
  exact (A.B.betaBar_apply A.z z _).symm.trans he.symm

theorem ordinary (j : Fin 2) : ClassicalPath (s := s)
    (fun z => oneFormEquiv X (A.B.betaBar A.z z) (basis j)) := by
  let T : ListSpace (0+1) →L[ℝ] ℝ := EuclideanSpace.proj ![j]
  refine (A.bounds.continuous.betaBar.map T).congr ?_
  intro z _
  exact Defect.one basis _ ![j]

theorem entry_le (i j : Fin 2) (z : PlaneEvent) (hz : z ∈ Planar.strip s) :
    ‖CutTrace.entry A.setting i j z‖ ≤ 2 := by
  let t : Time s := ⟨z.1,hz.1⟩
  have he : ‖A.setting.e z.1 z.2 i‖ ^ 2 ≤ 2 := (A.family.slice t).frame_column z.2 i
  exact (PiLp.norm_apply_le (A.setting.e z.1 z.2 i) j).trans
    (le_of_sq_le_sq (he.trans (by norm_num)) (by norm_num))

theorem beta_path (i : Fin 2) : ClassicalPath (s := s) (betaBar A.setting i) := by
  have hp (j : Fin 2) := (ordinary A j).smul (CutTrace.entry_smooth A.setting i j).continuousOn
    (entry_le A i j)
  refine ((hp 0).add (hp 1)).congr ?_
  intro z _
  rw [beta_row,Fin.sum_univ_two]
  rfl

theorem incoming_path : ClassicalPath (s := s) (incoming A) := by
  have hi (i : Fin 2) := (beta_path A i).map
    (((insert i).restrictScalars ℝ).comp Complex.ofRealCLM)
  refine ((hi 0).add (hi 1)).congr ?_
  intro z _
  rw [incoming,Fin.sum_univ_two]
  rfl

def scalarSlot (i : Fin 2) : ℝ →L[ℝ] W₁ :=
  ContinuousLinearMap.toSpanSingleton ℝ
    (WithLp.toLp 2 (EuclideanSpace.single i (1:ℂ),0) : W₁)

theorem datum_path : ClassicalPath (s := s) (datum A) := by
  have hr : ClassicalPath (s := s) A.setting.ρ := A.bounds.continuous.rho
  have hs : ClassicalPath (s := s) (sigma A.setting) := A.bounds.continuous.sigma
  have hn := A.setting.n_smooth.continuousOn
  have hb : ∀ z ∈ Planar.strip s, ‖A.setting.n z‖ ≤ massiveCost K₀ :=
    fun z hz => Massive.Correction.Bilinear.n_le A.massive hz
  have hp := ((hr.smul hn hb).map (scalarSlot 0)).add ((hs.smul hn hb).map (scalarSlot 1))
  refine hp.congr ?_
  intro z _
  apply Massive.W₁_ext <;> simp [scalarSlot,datum,Complex.real_smul]

end Curvature.Optical.Bootstrap.GraphSource
