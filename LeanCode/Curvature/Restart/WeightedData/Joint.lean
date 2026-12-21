import Curvature.Restart.WeightedData.Integrable
import Curvature.Restart.WeightedTransport.MetricEvolution
import Curvature.Analysis.CompactParameter

/-!
# Smooth spatial energy density in time and space

The local ambient representatives are used only to justify
differentiation under the compact integral. No uniform bounds
on their time derivatives are required.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Restart.Exterior
open RicciCoordinates (Γ part ricci)

set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false


namespace Joint
variable {J : Set ℝ} {R : ℝ} {F G : ℝ → X → ℝ}

theorem congr (h : Joint J R F) (he : ∀ t ∈ J, ∀ x ∈ exterior R, F t x = G t x) :
    Joint J R G := by
  intro t ht x hx
  obtain ⟨f,U,ho,hm,hs,hh⟩ := h t ht x hx
  exact ⟨f,U,ho,hm,hs,fun z hz => (hh hz).trans (he _ hz.2.1 _ hz.2.2)⟩

theorem smooth {f : X → ℝ} (hf : ContDiffOn ℝ ∞ f (exterior R)) :
    Joint J R (fun _ => f) := by
  intro t ht x hx
  refine ⟨f ∘ Prod.snd,Prod.snd ⁻¹' (exterior R : Set X),(exterior R).isOpen.preimage
    continuous_snd,hx,?_,fun _ _ => rfl⟩
  exact hf.comp contDiffOn_snd fun _ hy => hy

theorem add (h : Joint J R F) (k : Joint J R G) : Joint J R (fun t x => F t x + G t x) := by
  intro t ht x hx
  obtain ⟨f,U,ho,hm,hs,hh⟩ := h t ht x hx
  obtain ⟨g,V,ho',hm',hs',hh'⟩ := k t ht x hx
  exact ⟨fun z => f z + g z,U ∩ V,ho.inter ho',⟨hm,hm'⟩,
    (hs.mono inter_subset_left).add (hs'.mono inter_subset_right),
    fun _ hz => congrArg₂ (· + ·) (hh ⟨hz.1.1,hz.2⟩) (hh' ⟨hz.1.2,hz.2⟩)⟩

theorem mul (h : Joint J R F) (k : Joint J R G) : Joint J R (fun t x => F t x * G t x) := by
  intro t ht x hx
  obtain ⟨f,U,ho,hm,hs,hh⟩ := h t ht x hx
  obtain ⟨g,V,ho',hm',hs',hh'⟩ := k t ht x hx
  exact ⟨fun z => f z * g z,U ∩ V,ho.inter ho',⟨hm,hm'⟩,
    (hs.mono inter_subset_left).mul (hs'.mono inter_subset_right),
    fun _ hz => congrArg₂ (· * ·) (hh ⟨hz.1.1,hz.2⟩) (hh' ⟨hz.1.2,hz.2⟩)⟩

theorem sub_const (h : Joint J R F) (c : ℝ) : Joint J R (fun t x => F t x - c) := by
  simpa only [sub_eq_add_neg] using h.add
    (smooth (contDiffOn_const (c := -c) (s := (exterior R : Set X)) (𝕜 := ℝ) (n := ∞)))

theorem square (h : Joint J R F) : Joint J R (fun t x => F t x ^ 2) := by
  simp only [sq]
  exact h.mul h

theorem sum {ι : Type*} [Fintype ι] {F : ι → ℝ → X → ℝ} (h : ∀ i, Joint J R (F i)) :
    Joint J R (fun t x => ∑ i, F i t x) := by
  classical
  induction Finset.univ (α := ι) using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact smooth contDiffOn_const
  | @insert i z hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).add ih

theorem inv {g : ℝ → X → Mat} (hg : Joint J R g)
    (hp : ∀ t ∈ J, ∀ x ∈ exterior R, (g t x).PosDef) :
    Joint J R (fun t x => (g t x)⁻¹) := by
  intro t ht x hx
  obtain ⟨G,U,ho,hm,hs,he⟩ := hg t ht x hx
  let V := {z | IsUnit (G z)}
  have hv : IsOpen (U ∩ V) := hs.continuousOn.isOpen_inter_preimage ho
    (Units.isOpen (R := Mat))
  have hz : (t,x) ∈ V := by
    change IsUnit (G (t,x))
    rw [he (show (t,x) ∈ _ from ⟨hm,ht,hx⟩)]
    exact (g t x).isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr (hp t ht x hx).det_pos.ne')
  refine ⟨fun z => (G z)⁻¹,U ∩ V,hv,⟨hm,hz⟩,hv.contDiffOn_iff.mpr ?_,
    fun _ h => congrArg Inv.inv (he ⟨h.1.1,h.2⟩)⟩
  intro z hz
  have hu : IsUnit (G z) := hz.2
  simp_rw [Matrix.nonsing_inv_eq_ringInverse]
  exact (contDiffAt_ringInverse ℝ hu.unit).comp z (hs.contDiffAt (ho.mem_nhds hz.1))

end Joint

variable {R Λ M b t A : ℝ} {g k : ℝ → X → Mat} {n : ℝ → X → ℝ} {m : X → ℝ} {x : X}

theorem Joint.density_smooth {J : Set ℝ} (hg : Joint J R g) (hk : Joint J R k)
    (hs : ∀ s ∈ J, ContDiffOn ℝ ∞ (g s) (exterior R))
    (hp : ∀ s ∈ J, ∀ x ∈ exterior R, (g s x).PosDef) (hm : Multiplier R A m) :
    Joint J R (fun t => density (g t) (k t) m) := by
  have hi := hg.inv hp
  have hh (p r i j) := hg.H p r i j
  have hK (p i j) := hk.K p i j
  have hu : Joint J R (fun t => Usq (g t) (k t)) := by
    have hu' : Joint J R (fun t x => (weight x)⁻¹ ^ 2 *
        (∑ i, ∑ j, (g t x i j - I i j)^2) +
        (∑ p, ∑ i, ∑ j, Exterior.K (g t) p i j x ^ 2) + ∑ i, ∑ j, k t x i j ^ 2) := by
      refine Joint.add (Joint.add (Joint.mul (Joint.smooth ?_) ?_) ?_) ?_
      · exact (Weighted.weight_smooth.contDiffOn.inv (fun x _ => (Weighted.weight_pos x).ne')).pow _
      · exact Joint.sum fun i => Joint.sum fun j => ((hg.coord i j).sub_const _).square
      · exact Joint.sum fun p => Joint.sum fun i => Joint.sum fun j => (hg.K p i j).square
      · exact Joint.sum fun i => Joint.sum fun j => (hk.coord i j).square
    refine hu'.congr fun t ht x hx => ?_
    rw [Usq,D_K (hs t ht) hx,EuclideanSpace.real_norm_sq_eq]
    simp only [Karray,Fintype.sum_prod_type,WithLp.ofLp_toLp,frobenius_norm_sq,Matrix.sub_apply]
  have hz : ContDiffOn ℝ ∞ (ζ m) (exterior R) :=
    hm.smooth.div Weighted.weight_smooth.contDiffOn fun x _ => (Weighted.weight_pos x).ne'
  unfold density pairK pairH Karray Harray
  refine Joint.add (Joint.mul (Joint.smooth (hm.smooth.pow 2)) (Joint.add ?_ ?_))
    (Joint.mul (Joint.smooth (hz.pow 2)) hu)
  · exact Joint.sum fun p => Joint.sum fun i => Joint.sum fun j => Joint.sum fun l =>
      Joint.sum fun d => ((((hi.coord i l).mul (hi.coord j d)).mul (hK p i j)).mul (hK p l d))
  · exact Joint.sum fun p => Joint.sum fun i => Joint.sum fun j => Joint.sum fun l =>
      Joint.sum fun d => Joint.sum fun r => Joint.sum fun t =>
      (((((hi.coord i l).mul (hi.coord j d)).mul (hi.coord r t)).mul (hh p r i j)).mul (hh p t l d))

namespace Evolution
variable (h : Evolution R Λ M b g k n)
include h

theorem density_joint (hm : Multiplier R A m) :
    Joint (Ico 0 b) R (fun t => density (g t) (k t) m) :=
  h.g_smooth.density_smooth h.k_smooth (fun _ hs => (h.slice _ hs).g_smooth)
    (fun _ hs => (h.slice _ hs).metric.positive) hm

end Evolution
end Curvature.Restart.Exterior
