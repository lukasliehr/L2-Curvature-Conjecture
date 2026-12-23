import Curvature.ProductSlab.Impulse.FrameFields
import Curvature.Weighted.WeakCalculus.Partial

/-!
# Weak derivative maps of a graph path

Lemma `st:fd161-1:frame-maps`. On the open cylinder the frame maps are weak derivatives. The product
rule for smooth real coefficients gives `e_i(e_kv)`, and subtraction of `(∇_{e_i}e_k)v` gives the
covariant Hessian on the frame. The normal entry is `e₀v` when `Tv = w` weakly. The cut identities
are those of the combinations of coordinate fields.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff Distributions ENNReal LineDeriv Topology Matrix.Norms.L2Operator

noncomputable section

namespace Curvature.ProductSlab.Impulse

open Angular (Space)
open _root_.Curvature.Sobolev (HasWeakDeriv axis)
open Restart.Completed (Graph mulDist mulDist_ofFunction leibniz smooth_partial ofFunction
  ofFunction_apply weakDeriv_iff)
open Wave (Point)
open Wave.Normal

section Along

variable {O : Opens (Point 3)} {e : Point 3 → Space} {m : Point 3 → ℝ} {f g : Point 3 → ℂ}

theorem smooth_component (he : ContDiffOn ℝ ∞ e O) (a : Fin 3) :
    ContDiffOn ℝ ∞ (fun p => e p a) O :=
  (EuclideanSpace.proj a : Space →L[ℝ] ℝ).contDiff.comp_contDiffOn he

/-- The derivative `e(T) = ∑ₐeᵃ∂ₐT` of a distribution along a smooth spatial field. -/
def along (he : ContDiffOn ℝ ∞ e O) (T : 𝓓'(O, ℂ)) : 𝓓'(O, ℂ) :=
  ∑ a, mulDist (smooth_component he a) (∂_{((0:ℝ),axis a)} T : 𝓓'(O, ℂ))

theorem locally_smul (hm : ContinuousOn m O) (hf : LocallyIntegrableOn f O volume) :
    LocallyIntegrableOn (fun p => m p • f p) O volume :=
  LocallyIntegrableOn.continuousOn_smul O.isOpen.isLocallyClosed hf hm

theorem ofFunction_ae (h : f =ᵐ[volume.restrict O] g) (hf : LocallyIntegrableOn f O volume) :
    ofFunction volume O f = ofFunction volume O g := by
  ext ψ
  rw [ofFunction_apply hf,ofFunction_apply (hf.congr h)]
  exact Sobolev.test_integral_congr ψ h

theorem ofFunction_add (hf : LocallyIntegrableOn f O volume) (hg : LocallyIntegrableOn g O volume) :
    ofFunction volume O (fun p => f p + g p) = ofFunction volume O f + ofFunction volume O g := by
  ext ψ
  have h : LocallyIntegrableOn (fun p => f p + g p) O volume := hf.add hg
  change _ = ofFunction volume O f ψ + ofFunction volume O g ψ
  rw [ofFunction_apply h,ofFunction_apply hf,ofFunction_apply hg,
    ← integral_add (Sobolev.integrable_test_smul hf ψ) (Sobolev.integrable_test_smul hg ψ)]
  exact integral_congr_ae (.of_forall fun x => smul_add _ _ _)

/-- The weak product rule with a smooth real coefficient. -/
theorem weak_mul (hm : ContDiffOn ℝ ∞ m O) {v : Point 3} (h : HasWeakDeriv volume O [v] f g) :
    HasWeakDeriv volume O [v] (fun p => m p • f p)
      fun p => fderiv ℝ m p v • f p + m p • g p := by
  have h₁ := locally_smul hm.continuousOn h.source
  have h₂ := locally_smul hm.continuousOn h.target
  have h₃ := locally_smul (smooth_partial hm v).continuousOn h.source
  refine (weakDeriv_iff h₁ (h₃.add h₂) v).mpr ?_
  rw [← mulDist_ofFunction hm h.source h₁,leibniz,(weakDeriv_iff h.source h.target v).mp h,
    mulDist_ofFunction _ h.source h₃,mulDist_ofFunction hm h.target h₂]
  exact (ofFunction_add h₃ h₂).symm

/-- The derivative along a field of a function with weak partials. -/
theorem along_function (he : ContDiffOn ℝ ∞ e O) {g : Fin 3 → Point 3 → ℂ}
    (h : ∀ a, HasWeakDeriv volume O [((0:ℝ),axis a)] f (g a)) :
    along he (ofFunction volume O f) = ofFunction volume O fun p => ∑ a, e p a • g a p := by
  have hs (a : Fin 3) := locally_smul (smooth_component he a).continuousOn (h a).target
  rw [along,ofFunction_sum _ fun a _ => hs a]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [(weakDeriv_iff (h a).source (h a).target _).mp (h a),
    mulDist_ofFunction _ (h a).target (hs a)]

/-- The iterated derivative `e(e'f)` of a function with weak partials of second order. -/
theorem along_along {e' : Point 3 → Space} (he : ContDiffOn ℝ ∞ e O) (he' : ContDiffOn ℝ ∞ e' O)
    {g : Fin 3 → Point 3 → ℂ} {k : Fin 3 → Fin 3 → Point 3 → ℂ}
    (h : ∀ a b, HasWeakDeriv volume O [((0:ℝ),axis a)] (g b) (k a b))
    (hf : f =ᵐ[volume.restrict O] fun p => ∑ b, e' p b • g b p) :
    along he (ofFunction volume O f) = ofFunction volume O fun p =>
      ∑ b, (∑ a, e p a * fderiv ℝ (fun q => e' q b) p ((0:ℝ),axis a)) • g b p +
        ∑ a, ∑ b, (e p a * e' p b) • k a b p := by
  have h' (a : Fin 3) := (HasWeakDeriv.finset_sum Finset.univ fun b _ =>
    weak_mul (smooth_component he' b) (h a b)).congr (EventuallyEq.symm hf) EventuallyEq.rfl
  rw [along_function he h']
  refine congrArg _ (funext fun p => ?_)
  simp only [Finset.smul_sum,smul_add,smul_smul,Finset.sum_add_distrib,Finset.sum_smul]
  rw [Finset.sum_comm]

/-- The equation `∂_tf = nw` is `n⁻¹∂_tf = w`. -/
theorem normal_function (hm : ContDiffOn ℝ ∞ (fun p => (m p)⁻¹) O) (h₀ : ∀ p ∈ O, m p ≠ 0)
    {v : Point 3} (h : HasWeakDeriv volume O [v] f fun p => m p • g p) :
    mulDist hm (∂_{v} (ofFunction volume O f) : 𝓓'(O, ℂ)) = ofFunction volume O g := by
  have hl := locally_smul hm.continuousOn h.target
  rw [(weakDeriv_iff h.source h.target v).mp h,mulDist_ofFunction hm h.target hl]
  exact ofFunction_congr (fun p hp => by rw [smul_smul,inv_mul_cancel₀ (h₀ p hp),one_smul]) hl

end Along

namespace FrameField

variable {S Λ : ℝ} (G : Slab S Λ) (R : PathField → ℂ) (p : Point 3) (i k : Fin 3)

theorem sum_first : ∑ V, ((FrameField.first i).coeff G V p : ℂ) • R V =
    ∑ a, G.e i p a • R (.first a) := by
  rw [sum_fields]
  simp [coeff]

theorem sum_second : ∑ V, ((FrameField.second i k).coeff G V p : ℂ) • R V =
    ∑ b, G.frameDeriv i k p b • R (.first b) +
      ∑ a, ∑ b, (G.e i p a * G.e k p b) • R (.second a b) := by
  rw [sum_fields]
  simp [coeff]

theorem sum_hessian : ∑ V, ((FrameField.hessian i k).coeff G V p : ℂ) • R V =
    ∑ V, ((FrameField.second i k).coeff G V p : ℂ) • R V -
      ∑ c, G.frameCovariant i k p c • R (.first c) := by
  have h (c : Fin 3) : G.frameCovariant i k p c =
      G.frameDeriv i k p c + G.frameConnection i k p c := rfl
  rw [sum_second,sum_fields]
  simp only [h,add_smul,Finset.sum_add_distrib]
  simp [coeff]
  ring

theorem sum_partials : ∑ V, ((FrameField.partials i k).coeff G V p : ℂ) • R V =
    R (.second i k) := by
  rw [sum_fields]
  simp only [coeff,Pi.zero_apply,Complex.ofReal_zero,zero_smul,Finset.sum_const_zero,zero_add]
  rw [Finset.sum_eq_single i,Finset.sum_eq_single k]
  · simp
  · intro b _ hb
    simp [hb]
  · simp
  · intro a _ ha
    simp [ha]
  · simp

theorem sum_normal : ∑ V, (FrameField.normal.coeff G V p : ℂ) • R V = R .velocity := by
  rw [sum_fields]
  simp [coeff]

end FrameField

namespace Slab

variable {S Λ : ℝ} (G : Slab S Λ) {L : ℝ} {η : Ioc (0:ℝ) 1}

theorem open_strip : (openCylinder S L : Set (Point 3)) ⊆ strip 0 S :=
  openCylinder_subset.trans (prod_mono Subset.rfl (subset_univ _))

/-- The frame on the open cylinder. -/
theorem smooth_frame (i : Fin 3) : ContDiffOn ℝ ∞ (G.e i) (openCylinder S L) :=
  (G.smooth_e i).mono open_strip

theorem smooth_inv_lapse : ContDiffOn ℝ ∞ (fun p => (G.n p)⁻¹) (openCylinder S L) :=
  (G.smooth_n.mono open_strip).inv fun _ hp => (G.n_pos (open_strip hp)).ne'

theorem ae_open {p : ℝ × Space → Prop} (h : ∀ᵐ z ∂G.volumeOn (cylinder S L), p z) :
    ∀ᵐ z ∂(volume : Measure (ℝ × Space)).restrict (openCylinder S L), p z := by
  have h₁ := (G.volumeOn_ac L).ae_le h
  rw [← cylinder_measure] at h₁
  exact ae_mono (Measure.restrict_mono_set _ openCylinder_subset) h₁

theorem class_locally (hL : 0 ≤ L) (u : Lp ℂ 2 (G.volumeOn (cylinder S L))) :
    LocallyIntegrableOn u (openCylinder S L) volume := by
  have h : IntegrableOn u (cylinder S L) volume :=
    (G.square_coordinate L hL (Lp.memLp u)).integrable one_le_two
  exact h.locallyIntegrableOn.mono_set openCylinder_subset

/-- The spatial derivative of the frame in the coordinates of the slab. -/
theorem frameDeriv_sum (i k b : Fin 3) {p : Point 3} (hp : p ∈ openCylinder S L) :
    G.frameDeriv i k p b = ∑ a, G.e i p a * fderiv ℝ (fun q => G.e k q b) p ((0:ℝ),axis a) := by
  have hd := (((G.smooth_frame (L := L) k).contDiffAt
    ((openCylinder S L).isOpen.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt
  have h₁ : G.frameDeriv i k p = fderiv ℝ (G.e k) p ((0:ℝ),G.e i p) := by
    have hd' : HasFDerivAt (G.e k) (fderiv ℝ (G.e k) p) ((fun y : Space => (p.1,y)) p.2) := hd
    have h := (hd'.comp p.2 (hasFDerivAt_prodMk_right (𝕜 := ℝ) p.1 p.2)).fderiv
    exact congrArg (fun T : Space →L[ℝ] Space => T (G.e i p)) h
  have h₂ (v : Point 3) : fderiv ℝ (fun q => G.e k q b) p v = fderiv ℝ (G.e k) p v b := by
    have h := ((EuclideanSpace.proj b : Space →L[ℝ] ℝ).hasFDerivAt.comp p hd).fderiv
    exact congrArg (fun T : Point 3 →L[ℝ] ℝ => T v) h
  have h₃ : ((0:ℝ),G.e i p) = ∑ a, G.e i p a • ((0:ℝ),axis a) := by
    have h := Restart.Completed.apply_eq_sum (ContinuousLinearMap.inr ℝ ℝ Space) (G.e i p)
    exact h
  rw [h₁,← h₂,h₃,map_sum]
  exact Finset.sum_congr rfl fun a _ => map_smul _ _ _

section Weak

variable (hL : 0 ≤ L) (z : C(Icc 0 S, Graph η)) (i k : Fin 3)

theorem first_ae : G.frameMap L (.first i) z =ᵐ[G.volumeOn (cylinder S L)]
    fun p => ∑ a, G.e i p a • G.restriction L (.first a) z p := by
  filter_upwards [G.frameMap_ae L (.first i) z] with p hp
  exact hp.trans (FrameField.sum_first G (fun V => G.restriction L V z p) p i)

theorem second_ae : G.frameMap L (.second i k) z =ᵐ[G.volumeOn (cylinder S L)]
    fun p => ∑ b, G.frameDeriv i k p b • G.restriction L (.first b) z p +
      ∑ a, ∑ b, (G.e i p a * G.e k p b) • G.restriction L (.second a b) z p := by
  filter_upwards [G.frameMap_ae L (.second i k) z] with p hp
  exact hp.trans (FrameField.sum_second G (fun V => G.restriction L V z p) p i k)

theorem partials_ae : G.frameMap L (.partials i k) z =ᵐ[G.volumeOn (cylinder S L)]
    G.restriction L (.second i k) z := by
  filter_upwards [G.frameMap_ae L (.partials i k) z] with p hp
  exact hp.trans (FrameField.sum_partials G (fun V => G.restriction L V z p) p i k)

/-- The Hessian on the frame is `e_ie_kv - (∇_{e_i}e_k)v`. -/
theorem frame_hessian : G.frameMap L (.hessian i k) z =ᵐ[G.volumeOn (cylinder S L)]
    fun p => G.frameMap L (.second i k) z p -
      ∑ c, G.frameCovariant i k p c • G.restriction L (.first c) z p := by
  filter_upwards [G.frameMap_ae L (.hessian i k) z,G.frameMap_ae L (.second i k) z] with p h₁ h₂
  refine (h₁.trans (FrameField.sum_hessian G (fun V => G.restriction L V z p) p i k)).trans ?_
  exact congrArg (· - _) h₂.symm

/-- If `Tv = w` weakly in the slab, a function with the slices v has the weak derivative `e₀v = w`
on the open cylinder. -/
theorem normal_slices {P W : ℝ × Space → ℂ}
    (hP : AEStronglyMeasurable P (G.volumeOn (cylinder S L)))
    (hW : AEStronglyMeasurable W (G.volumeOn (cylinder S L)))
    (sP : ∀ᵐ t ∂stripTime 0 S, (fun x => P (t,x)) =ᵐ[volume.restrict (cube L)]
      graphPosition G.lt.le z t)
    (sW : ∀ᵐ t ∂stripTime 0 S, (fun x => W (t,x)) =ᵐ[volume.restrict (cube L)]
      graphVelocity G.lt.le z t)
    (h : (∂_{direction (d := 3) 0} (stripDist 0 S (graphPosition G.lt.le z)) :
      𝓓'(openStrip 0 S, ℂ)) = stripDist 0 S fun t x => G.n (t,x) • graphVelocity G.lt.le z t x) :
    mulDist G.smooth_inv_lapse (∂_{direction (d := 3) 0} (ofFunction volume (openCylinder S L) P) :
      𝓓'(openCylinder S L, ℂ)) = ofFunction volume (openCylinder S L) W := by
  have hu := position_curve G.lt.le z
  have hv := lapse_curve G.toNormalMetric G.lt.le z
  obtain ⟨f,hf⟩ := hu.joint
  obtain ⟨g,hg⟩ := hv.joint
  have hi := (hu.source.locally hf).mono_set openStrip_subset
  have hj := (hv.source.locally hg).mono_set openStrip_subset
  rw [stripDist_eq hf (hu.source.locally hf),stripDist_eq hg (hv.source.locally hg)] at h
  have hO : openCylinder S L ≤ openStrip 0 S := prod_mono Subset.rfl (subset_univ _)
  have hw := ((weakDeriv_iff hi hj _).mpr h).restrict hO
  have e₁ : f =ᵐ[G.volumeOn (cylinder S L)] P := by
    refine G.ext_slices L hf.measurable.aestronglyMeasurable hP ?_
    filter_upwards [hf.slices,sP] with t h₁ h₂
    exact EventuallyEq.trans (ae_restrict_of_ae h₁) h₂.symm
  have hn : AEStronglyMeasurable G.n (G.volumeOn (cylinder S L)) :=
    ((G.smooth_n.continuousOn.mono (prod_mono Subset.rfl (subset_univ _))).aestronglyMeasurable
      (cylinder_measurable S L)).mono_ac (withDensity_absolutelyContinuous _ _)
  have e₂ : g =ᵐ[G.volumeOn (cylinder S L)] fun p => G.n p • W p := by
    refine G.ext_slices L hg.measurable.aestronglyMeasurable (hn.smul hW) ?_
    filter_upwards [hg.slices,sW] with t h₁ h₂
    refine EventuallyEq.trans (ae_restrict_of_ae h₁) ?_
    filter_upwards [h₂] with x hx
    exact congrArg (G.n (t,x) • ·) hx.symm
  exact normal_function G.smooth_inv_lapse (fun p hp => (G.n_pos (open_strip hp)).ne')
    (hw.congr (G.ae_open e₁) (G.ae_open e₂))

/-- The normal entry is the weak derivative `e₀v` if `Tv = w` weakly in the slab. -/
theorem frame_normal (h : (∂_{direction (d := 3) 0} (stripDist 0 S (graphPosition G.lt.le z)) :
      𝓓'(openStrip 0 S, ℂ)) =
        stripDist 0 S fun t x => G.n (t,x) • graphVelocity G.lt.le z t x) :
    mulDist G.smooth_inv_lapse (∂_{direction (d := 3) 0} (ofFunction volume (openCylinder S L)
        (G.restriction L .position z)) : 𝓓'(openCylinder S L, ℂ)) =
      ofFunction volume (openCylinder S L) (G.frameMap L .normal z) :=
  G.normal_slices z (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _)
    (G.restriction_slices L .position z) (G.frameMap_slices L .normal z) h

include hL

/-- The first frame derivatives of the position. -/
theorem frame_first : along (G.smooth_frame i)
      (ofFunction volume (openCylinder S L) (G.restriction L .position z)) =
    ofFunction volume (openCylinder S L) (G.frameMap L (.first i) z) :=
  (along_function _ fun a => (G.restriction_weak L hL z a a).1).trans
    (ofFunction_ae (G.ae_open (G.first_ae z i)) (G.class_locally hL _)).symm

/-- The iterated frame derivatives of the position. -/
theorem frame_second : along (G.smooth_frame i)
      (ofFunction volume (openCylinder S L) (G.frameMap L (.first k) z)) =
    ofFunction volume (openCylinder S L) (G.frameMap L (.second i k) z) := by
  refine (along_along (G.smooth_frame i) (G.smooth_frame k)
    (fun a b => (G.restriction_weak L hL z a b).2.1) (G.ae_open (G.first_ae z k))).trans ?_
  refine (ofFunction_ae ?_ (G.class_locally hL _)).symm
  filter_upwards [G.ae_open (G.second_ae z i k),
    ae_restrict_mem (openCylinder S L).isOpen.measurableSet] with p h₁ hp
  refine h₁.trans (congrArg (· + _) (Finset.sum_congr rfl fun b _ => ?_))
  exact congrArg (· • G.restriction L (.first b) z p) (G.frameDeriv_sum i k b hp)

/-- The coordinate Hessian consists of the iterated weak partials of the position. -/
theorem frame_partials : HasWeakDeriv volume (openCylinder S L) [((0:ℝ),axis i),((0:ℝ),axis k)]
    (G.restriction L .position z) (G.frameMap L (.partials i k) z) :=
  (G.restriction_weak L hL z i k).2.2.congr EventuallyEq.rfl
    (EventuallyEq.symm (G.ae_open (G.partials_ae z i k)))

end Weak

end Slab

/-- Lemma `st:fd161-1:frame-maps`. The maps `G.frameMap L F` are bounded and complex linear by their
type. Their time slices are the frame fields, with the covariant Hessian of the slice metric. On the
open cylinder they are the weak derivatives `e_iv`, `∂_i∂_kv`, `e_i(e_kv)` and
`e_ie_kv - (∇_{e_i}e_k)v`, and the normal entry is `e₀v` when `Tv = w` weakly. Every map of the cut
path is the integral of the same map of the cut orbits. -/
theorem frame_maps {S Λ : ℝ} {G : Slab S Λ} {η : Ioc (0:ℝ) 1} {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] [CompleteSpace X] [SeparableSpace X] (D : Data G η X) {L : ℝ} (hL : 0 < L) :
    (∀ (F : FrameField) (z : C(Icc 0 S, Graph η)), ∀ᵐ t ∂stripTime 0 S,
      (fun x => G.frameMap L F z (t,x)) =ᵐ[volume.restrict (cube L)]
        F.value G t (z (clamp G.lt t))) ∧
    (∀ (z : C(Icc 0 S, Graph η)) (i k : Fin 3),
      along (G.smooth_frame i) (ofFunction volume (openCylinder S L)
        (G.restriction L .position z)) =
          ofFunction volume (openCylinder S L) (G.frameMap L (.first i) z) ∧
      HasWeakDeriv volume (openCylinder S L) [((0:ℝ),axis i),((0:ℝ),axis k)]
        (G.restriction L .position z) (G.frameMap L (.partials i k) z) ∧
      along (G.smooth_frame i) (ofFunction volume (openCylinder S L)
        (G.frameMap L (.first k) z)) =
          ofFunction volume (openCylinder S L) (G.frameMap L (.second i k) z) ∧
      G.frameMap L (.hessian i k) z =ᵐ[G.volumeOn (cylinder S L)] fun p =>
        G.frameMap L (.second i k) z p -
          ∑ c, G.frameCovariant i k p c • G.restriction L (.first c) z p) ∧
    (∀ z : C(Icc 0 S, Graph η),
      (∂_{direction (d := 3) 0} (stripDist 0 S (graphPosition G.lt.le z)) :
        𝓓'(openStrip 0 S, ℂ)) = stripDist 0 S (fun t x =>
          G.n (t,x) • graphVelocity G.lt.le z t x) →
      mulDist G.smooth_inv_lapse (∂_{direction (d := 3) 0} (ofFunction volume (openCylinder S L)
        (G.restriction L .position z)) : 𝓓'(openCylinder S L, ℂ)) =
          ofFunction volume (openCylinder S L) (G.frameMap L .normal z)) ∧
    ∀ h : ℝ → X, Integrable h (stripTime 0 S) → ∀ F : FrameField,
      Integrable (fun s => masked ℂ Prod.fst s (G.frameMap L F (D.path (h s)))) (stripTime 0 S) ∧
      G.frameMap L F (cutPath D.A h) =
        ∫ s, masked ℂ Prod.fst s (G.frameMap L F (D.path (h s))) ∂stripTime 0 S :=
  ⟨G.frameMap_slices L,fun z i k => ⟨G.frame_first hL.le z i,G.frame_partials hL.le z i k,
    G.frame_second hL.le z i k,G.frame_hessian z i k⟩,G.frame_normal,
    fun _ hh _ => G.combine_cut L _ _ D.orbits hh⟩

end Curvature.ProductSlab.Impulse
