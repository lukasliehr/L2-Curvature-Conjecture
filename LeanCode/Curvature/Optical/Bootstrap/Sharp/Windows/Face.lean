import Curvature.Optical.Bootstrap.Sharp.Windows.Basic
import Curvature.Optical.Bootstrap.Blocks.Continuity
import Curvature.Optical.Bootstrap.Joint.Cap

/-!
# Window sums on a small face

In `st:a16-sharp:main` use the prescribed area block on the original
face at each time. The real area norm agrees with the Hodge output
even at an exceptional time for a product-measure representative.
Continuity uses the specified spatial L² path on the closed interval.
-/

open Filter MeasureTheory Set
open scoped ENNReal Topology
noncomputable section

namespace Curvature.Optical.Bootstrap.SharpEstimate

open Sharp (X Cutoff slab)
open Sharp.Frame (ListSpace)
open Angular (Space)
open Heat (Profiles)
open Heat.Parameter (Time Lists)
open Massive (Admissible)
open Massive.EnergyProduct (restrict)

variable {C : Cutoff} {p : Profiles} {K₀ h η s : ℝ} (A : SmallFace C p K₀ h η s)
    {r : ℕ} {u : PlaneEvent → ListSpace r}

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1536
set_option maxHeartbeats 550000

def areaBlocks (p : Profiles) {H : Hodge.Setting s Space Space} (L : Hodge.Comparison H)
    (u : PlaneEvent → ListSpace r) (j : ℕ) (t : Time s) :=
  L.areaNorm t (L.output p (restrict s u) j t)

theorem areaBlocks_eq {v : Time s → Lists r}
    (he : ∀ t : Time s, ⇑(v t) =ᵐ[volume] fun x => u (t,x)) (j : ℕ) (t : Time s) :
    areaBlocks p A.comparison u j t = ‖A.family.areaBlock p v j t‖ₑ := by
  have hh : Fourier.ProductL2.slice volume (restrict s u) = v :=
    funext fun a => Fourier.ProductL2.slice_of_ae (he a).symm
  have ht := A.massive.output_area A.small p (restrict s u) j t
  rw [hh] at ht
  exact ht

theorem windows (hu : ClassicalPath (s := s) u) (hm : AEStronglyMeasurable u (slab s))
    (hb : A.comparison.B0 p (restrict s u) < ⊤) :
    WindowControl (areaBlocks p A.comparison u) (A.comparison.B0 p (restrict s u)) := by
  obtain ⟨v,hv,he⟩ := hu
  have ha : Admissible .sup (restrict s u) v :=
    ⟨hm.comp_quasiMeasurePreserving (Planar.Bands.restrict_measure s).quasiMeasurePreserving,
      by simp,fun _ => he⟩
  refine ⟨fun j => ?_,?_,hb⟩
  · have hc := ENNReal.continuous_ofReal.comp (A.family.areaBlock_norm_continuous p hv j)
    exact hc.congr fun t => (ofReal_norm _).trans (areaBlocks_eq A he j t).symm
  rw [← A.all_times ha,A.area_blocks ha]
  exact tsum_congr fun j => iSup_congr (areaBlocks_eq A he j)

theorem w_windows (hu : ClassicalPath (s := s) (A.setting.list A.w))
    (hb : A.comparison.B0 p (restrict s (A.setting.list A.w)) < ⊤) :
    WindowControl (areaBlocks p A.comparison (A.setting.list A.w))
      (A.comparison.B0 p (restrict s (A.setting.list A.w))) := by
  refine windows A hu ?_ hb
  rw [Sharp.slab_closed]
  exact (Joint.Trace.w_smooth A).continuousOn.aestronglyMeasurable
    (measurableSet_Icc.prod MeasurableSet.univ)

theorem mass_windows (hu : ClassicalPath (s := s) A.mass)
    (hb : A.comparison.B0 p (restrict s (A.setting.list (scalarField A.mass))) < ⊤) :
    WindowControl (areaBlocks p A.comparison (A.setting.list (scalarField A.mass)))
      (A.comparison.B0 p (restrict s (A.setting.list (scalarField A.mass)))) := by
  refine windows A (Joint.mass_list_path A hu) ?_ hb
  rw [Joint.Cap.scalar_list,Sharp.slab_open]
  have hc : ContinuousOn A.mass (Sharp.openSlab s) :=
    fun _ hz => (A.mass_regular hz).1.continuousAt.continuousWithinAt
  exact (Joint.Cap.scalarWords.continuous.comp_continuousOn hc).aestronglyMeasurable
    (Sharp.openSlab s).isOpen.measurableSet

end Curvature.Optical.Bootstrap.SharpEstimate
