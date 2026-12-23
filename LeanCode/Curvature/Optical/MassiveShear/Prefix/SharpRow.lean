import Curvature.Optical.Bootstrap.Blocks.Norms.Trace
import Curvature.Optical.Bootstrap.Joint.Trace
import Curvature.Optical.Bootstrap.Sharp.Positive
import Curvature.Optical.MassiveShear.Estimates.Enlarge
import Curvature.Optical.MassiveShear.Prefix.Curvature

/-!
# The sharp row of a prefix face

For Theorem `st:fd115-2:massive`, item 5 of `st:a19-massive-shear:setting`. The sharp estimate
`st:a16-sharp:main` bounds the ray norm of `κ̄` and the sum of the suprema of the heat blocks of
`d_Pτ` on the same face, in the same chart and frame and with the same profiles. The blocks at all
times are those of the family of planes of the face, for every comparison constant.
-/

open Filter MeasureTheory Set Module Manifold IsManifold
open scoped ENNReal ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.MassiveShear.Prefix

open AngularGeometry AngularGeometry.NormalSlab
open Angular (Sphere Space)
open Heat.Parameter (Time)
open Massive (Admissible atTime)
open Massive.EnergyProduct (restrict)
open Sharp (X)

variable {C : Sharp.Cutoff} {p : Heat.Profiles} {K₀ h η S : ℝ}
    (A : Bootstrap.SmallFace C p K₀ h η S)

/-- A finite block norm gives the classes of the list of `d_Pτ` at every time. -/
theorem w_admissible (hf : A.comparison.B0 p (restrict S (A.setting.list A.w)) < ⊤) :
    ∃ u, Admissible .sup (restrict S (A.setting.list A.w)) u := by
  have h : A.comparison.AllTimes p (restrict S (A.setting.list A.w)) := by
    by_contra hn
    rw [Hodge.Comparison.B0,if_neg hn] at hf
    exact lt_irrefl _ hf
  have hm (t : Time S) : MemLp (fun x => A.setting.list A.w (t,x)) 2 volume := by
    have h₁ := h.good t
    rw [Hodge.Comparison.admissible,← A.comparison.measure t] at h₁
    exact (A.comparison.leaf t).P.memLp_iff.mp h₁
  exact ⟨fun t => (hm t).toLp _,Bootstrap.Blocks.admissible
    (Bootstrap.Joint.Trace.w_smooth A).continuousOn fun t => (hm t).coeFn_toLp⟩

variable {G : Geometry S} {v : ℝ} {θ : Sphere} (H : Carries A.setting G v θ)

/-- The list of `d_Pτ` on the face. -/
theorem w_list :
    H.face.list (fun q => one (G.phase.gradP θ (fun q => PhaseSlab.tau G.phase q θ) q)) =
      restrict S (A.setting.list A.w) :=
  funext fun q => (H.one_list (W := A.setting.w)
    (a := G.phase.gradP θ fun q => PhaseSlab.tau G.phase q θ)
      (H.dtau_value (z := (q.1.val,q.2)) ⟨q.1.2,mem_univ _⟩)).symm

theorem rayQ_le : H.face.rayQ (G.mag θ fun q => one (G.phase.jet q θ).U) ≤
    Sharp.Q S (A.setting.list A.setting.kappaBar) := by
  change eLpNorm (fun x : X => eLpNorm
      (fun t : ℝ => (G.mag θ fun q => one (G.phase.jet q θ).U) (H.face.Φ (t,x))) 2 (Sharp.time S)) ⊤
        volume ≤
    eLpNorm (fun x : X => eLpNorm (fun t : ℝ => A.setting.list A.setting.kappaBar (t,x)) 2
      (Sharp.time S)) ⊤ volume
  refine eLpNorm_mono_enorm fun x => ?_
  rw [enorm_eq_self,enorm_eq_self]
  refine eLpNorm_mono_ae ((ae_restrict_mem measurableSet_Icc).mono fun t ht => ?_)
  have hz : (t,x) ∈ ClosedData.cylinder 0 S X := ⟨ht,mem_univ _⟩
  have h₁ := H.mag_one hz (W := A.setting.kappaBar) (a := fun q => (G.phase.jet q θ).U)
    (H.kappaBar_value hz)
  exact (congrArg norm h₁).trans_le (norm_norm _).le

section Family

variable {K h' η' : ℝ} (hs : ∀ t, (atTime H.face.setting t).Bounds K h' η')
    (hc : h' + η' ≤ (2*K)⁻¹)

theorem family_metric (t : Time S) :
    ((H.face.family hs hc).slice t).g = (A.family.slice t).g :=
  funext fun y => (H.chart_gamma (z := (t.1,y)) ⟨t.2,mem_univ _⟩).trans (A.slice_metric t y).symm

theorem family_frame (t : Time S) :
    ((H.face.family hs hc).slice t).e = (A.family.slice t).e := (A.slice_frame t).symm

end Family

/-- The block norm on the face is the one of the sharp prefix. -/
theorem besov_eq {K h' η' : ℝ} (hs : ∀ t, (atTime H.face.setting t).Bounds K h' η')
    (hc : h' + η' ≤ (2*K)⁻¹) (hf : A.comparison.B0 p (restrict S (A.setting.list A.w)) < ⊤) :
    H.face.besov hs hc p
      (fun q => one (G.phase.gradP θ (fun q => PhaseSlab.tau G.phase q θ) q)) =
      A.comparison.B0 p (restrict S (A.setting.list A.w)) := by
  obtain ⟨u,hu⟩ := w_admissible A hf
  have h₁ : (H.face.family hs hc).Y p .sup (restrict S (A.setting.list A.w)) =
      A.family.Y p .sup (restrict S (A.setting.list A.w)) :=
    Massive.Family.Y_congr (H.face.family hs hc) A.family (family_metric A H hs hc)
      (family_frame A H hs hc) p .sup _
  exact ((congrArg ((H.face.family hs hc).Y p .sup) (w_list A H)).trans h₁).trans (A.all_times hu)

/-- Item 5. -/
theorem sharp_le {K B h' η' : ℝ} (hs : ∀ t, (atTime H.face.setting t).Bounds K h' η')
    (hc : h' + η' ≤ (2*K)⁻¹)
    (h₆ : Bootstrap.Degenerate.six A.toSelection A.comparison ≤ ENNReal.ofReal (B*η)) :
    H.face.rayQ (G.mag θ fun q => one (G.phase.jet q θ).U) + H.face.besov hs hc p
      (fun q => one (G.phase.gradP θ (fun q => PhaseSlab.tau G.phase q θ) q)) ≤
      ENNReal.ofReal (B*η) := by
  let L := A.comparison
  let b := L.B0 p (restrict S (A.setting.list A.w))
  have h₁ : Sharp.Q S (A.setting.list A.setting.kappaBar) + b ≤ ENNReal.ofReal (B*η) := by
    refine le_trans ?_ h₆
    unfold Bootstrap.Degenerate.six
    refine le_trans ?_ le_self_add
    refine add_le_add ?_ le_rfl
    exact (le_add_self.trans le_self_add).trans le_self_add
  have hf : b < ⊤ := (le_add_self.trans h₁).trans_lt ENNReal.ofReal_lt_top
  rw [besov_eq A H hs hc hf]
  exact (add_le_add (rayQ_le A H) le_rfl).trans h₁

end Curvature.Optical.MassiveShear.Prefix
