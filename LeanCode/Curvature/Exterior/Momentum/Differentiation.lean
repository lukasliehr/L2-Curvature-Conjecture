import Curvature.Calculus.ClosedFlow.Spatial
import Curvature.Sobolev.Directional
import Curvature.Graph.JetBound.Composition

/-!
# Time derivatives of parameter jets

For `st:fd094-2:higher-momentum`, continuity of the parameter
derivatives holds on the whole closed interval. Move the time
derivative to the innermost slot only on the open interior.
-/

open Filter Set
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Exterior.Momentum

open Sobolev (directional directional_perm directional_eq_iteratedFDeriv)
open Graph.JetBound (finite)

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {I : Set ℝ} {O : Set E} {t a b : ℝ} {w : E}
    {f : ℝ × E → F} {n : ℕ}

theorem continuous_parameter (ho : IsOpen O) (hf : ContDiffOn ℝ ∞ f (Icc a b ×ˢ O))
    (hw : w ∈ O) (u : Fin n → E) :
    ContinuousOn (fun r => iteratedFDeriv ℝ n (fun y => f (r,y)) w u) (Icc a b) := by
  by_cases hab : a < b
  · have hc := (Calculus.ClosedFlow.slab_spatial hab ho hf).continuous_jet n le_top
    have hg : ContinuousOn (fun r => Parabolic.spatialJet n f (r,w)) (Icc a b) :=
      hc.comp (continuous_id.prodMk continuous_const).continuousOn (fun _ hr => ⟨hr,hw⟩)
    exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin n => E) F u).continuous.comp_continuousOn hg
  exact (Set.subsingleton_Icc_of_ge (le_of_not_gt hab)).continuousOn _

theorem smooth_parameter (hf : ContDiffOn ℝ ∞ f (I ×ˢ O)) (ht : t ∈ I) :
    ContDiffOn ℝ ∞ (fun w => f (t,w)) O :=
  hf.comp (contDiffOn_const.prodMk contDiffOn_id) fun _ hx => ⟨ht,hx⟩

private theorem smooth_word {D : Set (ℝ × E)} (ho : IsOpen D) (hf : ContDiffOn ℝ ∞ f D)
    (l : List (ℝ × E)) : ContDiffOn ℝ ∞ (directional l f) D := by
  induction l with
  | nil => exact hf
  | cons v l ih =>
    exact (ih.fderiv_of_isOpen ho (m := ∞) (by simp)).clm_apply contDiffOn_const

private theorem slice_word (hi : IsOpen I) (ho : IsOpen O)
    (hf : ContDiffOn ℝ ∞ f (I ×ˢ O)) (ht : t ∈ I) (l : List E) :
    EqOn (directional l (fun y => f (t,y)))
      (fun y => directional (l.map (fun v => (0,v))) f (t,y)) O := by
  induction l with
  | nil => exact fun _ _ => rfl
  | cons v l ih =>
    intro y hy
    let L : List (ℝ × E) := l.map fun u => (0,u)
    have hd := ((smooth_word (hi.prod ho) hf L).contDiffAt ((hi.prod ho).mem_nhds
      (show (t,y) ∈ I ×ˢ O from ⟨ht,hy⟩))).differentiableAt (by simp)
    change fderiv ℝ (directional l _) y v = _
    rw [(ih.eventuallyEq_of_mem (ho.mem_nhds hy)).fderiv_eq]
    exact DFunLike.congr_fun (hd.hasFDerivAt.comp (f := fun z => (t,z)) y
      (hasFDerivAt_prodMk_right (𝕜 := ℝ) t y)).fderiv v

private theorem at_time {w : E} (hd : DifferentiableAt ℝ f (t,w)) :
    HasDerivAt (fun r => f (r,w)) (fderiv ℝ f (t,w) (1,0)) t :=
  hd.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id' t).prodMk (hasDerivAt_const t w))

private theorem last_time (l : List (ℝ × E)) :
    directional (l++[(1,0)]) f = directional l (fun z => fderiv ℝ f z (1,0)) := by
  induction l with
  | nil => rfl
  | cons v l ih =>
    rw [List.cons_append,directional,ih]
    rfl

private theorem slice_eval (hi : IsOpen I) (ho : IsOpen O)
    (hf : ContDiffOn ℝ ∞ f (I ×ˢ O)) (ht : t ∈ I) (hw : w ∈ O) (u : Fin n → E) :
    iteratedFDeriv ℝ n (fun y => f (t,y)) w u =
      directional ((List.ofFn u).map (fun v => (0,v))) f (t,w) :=
  (directional_eq_iteratedFDeriv ho ((smooth_parameter hf ht).of_le (finite n))
    le_rfl u hw).symm.trans (slice_word hi ho hf ht (List.ofFn u) hw)

/-- Commute the time and parameter derivatives without any time
extension of the right-hand side. Its values at this time suffice. -/
theorem derivative_parameter (hi : IsOpen I) (ho : IsOpen O)
    (hf : ContDiffOn ℝ ∞ f (I ×ˢ O)) (ht : t ∈ I) (hw : w ∈ O)
    {g : E → F} (hg : ∀ y ∈ O, HasDerivAt (fun r => f (r,y)) (g y) t) (u : Fin n → E) :
    HasDerivAt (fun r => iteratedFDeriv ℝ n (fun y => f (r,y)) w u)
      (iteratedFDeriv ℝ n g w u) t := by
  let L : List (ℝ × E) := (List.ofFn u).map fun v => (0,v)
  let G := fun z => fderiv ℝ f z (1,0)
  have hp : (t,w) ∈ I ×ˢ O := ⟨ht,hw⟩
  have hd := ((smooth_word (hi.prod ho) hf L).contDiffAt
    ((hi.prod ho).mem_nhds hp)).differentiableAt (by simp)
  have hG : ContDiffOn ℝ ∞ G (I ×ˢ O) :=
    (hf.fderiv_of_isOpen (hi.prod ho) (m := ∞) (by simp)).clm_apply contDiffOn_const
  have he : g =ᶠ[𝓝 w] fun y => G (t,y) := by
    filter_upwards [ho.mem_nhds hw] with y hy
    exact (hg y hy).unique (at_time ((hf.contDiffAt ((hi.prod ho).mem_nhds
      (show (t,y) ∈ I ×ˢ O from ⟨ht,hy⟩))).differentiableAt (by simp)))
  have hh : directional ([(1,0)] ++ L) f (t,w) = directional (L ++ [(1,0)]) f (t,w) :=
    directional_perm (hi.prod ho) (hf.of_le (finite _)) le_rfl List.perm_append_comm hp
  rw [last_time] at hh
  rw [(he.iteratedFDeriv ℝ n).eq_of_nhds,slice_eval hi ho hG ht hw,← hh]
  exact (at_time hd).congr_of_eventuallyEq
    ((hi.eventually_mem ht).mono fun _ hr => slice_eval hi ho hf hr hw u)

end Curvature.Exterior.Momentum
