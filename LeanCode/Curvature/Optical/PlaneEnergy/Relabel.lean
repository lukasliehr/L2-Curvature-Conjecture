import Curvature.Geometry.IsometricPullbacks.Derivative
import Curvature.Optical.FixedFace.Slots
import Curvature.Optical.PlaneEnergy.Connection
import Curvature.Optical.PlaneEnergy.Hodge.Leaf
import Curvature.Optical.PlaneEnergy.Mixed
import Curvature.Optical.PlaneEnergy.Products
import Curvature.Optical.ShortNull.Half.Transition
import Curvature.Sharp.Frame.Density

/-!
# Change of labels in a plane energy

Two planes of `st:fm109-3:plane-energy` over the same interval can describe one transported face in
two systems of labels. A time-independent diffeomorphism of the labels which identifies the section
metrics, the lapse and the time connections identifies the lengths, the section gradients, the
derivatives `D_L` and the measures. Hence all energies agree.
-/

open Filter MeasureTheory Module Set Manifold
open scoped ContDiff ENNReal Manifold
noncomputable section

namespace Curvature.Optical.PlaneEnergy

open FixedFace (length_basis)
open Planar (Base strip)
open Sharp (X slab)
open Sharp.Frame (basis SlabField Smooth slabMeasure densityMeasure density_integral density_smooth)
open ShortNull (PlaneIso)
open Tensor (covariantEquiv)

variable {K K₁ K₂ s : ℝ}

/-- The measure `dν = n dt dA_t` as an iterated integral. -/
theorem lintegral_nu (H : PlaneEnergy K s) {f : Base → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ z, f z ∂H.ν = ∫⁻ t, ∫⁻ y, ENNReal.ofReal (H.n (t,y)) * f (t,y) ∂(H.P t).μ ∂Sharp.time s := by
  have hm : MeasurableSet (strip s) := measurableSet_Icc.prod MeasurableSet.univ
  let n : Base → ℝ := (strip s).indicator H.n
  have hn : Measurable n := by
    have h₁ : (strip s).restrict n = (strip s).restrict H.n :=
      funext fun z => indicator_of_mem z.property _
    have h₂ : (strip s)ᶜ.restrict n = fun _ => 0 :=
      funext fun z => indicator_of_notMem z.property _
    refine measurable_of_restrict_of_restrict_compl hm ?_ ?_
    · rw [h₁]
      exact (continuousOn_iff_continuous_restrict.mp H.smooth.continuousOn).measurable
    · rw [h₂]
      exact measurable_const
  have he : (fun z => ENNReal.ofReal (H.n z)) =ᵐ[H.μ] fun z => ENNReal.ofReal (n z) := by
    have h : ∀ᵐ z ∂slab s, z ∈ strip s := by
      rw [WeightedSlab.slab_eq]
      exact ae_restrict_mem hm
    exact (withDensity_absolutelyContinuous _ _).ae_le (h.mono fun z hz => by
      change _ = ENNReal.ofReal ((strip s).indicator H.n z)
      rw [indicator_of_mem hz])
  rw [ν,densityMeasure,withDensity_congr_ae he,lintegral_withDensity_eq_lintegral_mul _
    hn.ennreal_ofReal hf]
  refine (density_integral H.P H.metric (hn.ennreal_ofReal.mul hf)).trans ?_
  refine lintegral_congr_ae ((ae_restrict_mem measurableSet_Icc).mono fun t ht => ?_)
  refine lintegral_congr fun y => ?_
  change ENNReal.ofReal ((strip s).indicator H.n (t,y)) * f (t,y) = _
  rw [indicator_of_mem (show ((t,y) : Base) ∈ strip s from ⟨ht,mem_univ _⟩)]

/-- A time-independent change of labels which identifies the metrics, the lapse and the time
connections of two planes. -/
structure Relabel (H₁ : PlaneEnergy K₁ s) (H₂ : PlaneEnergy K₂ s) where
  map : Diffeomorph 𝓘(ℝ,X) 𝓘(ℝ,X) X X ∞
  metric : ∀ t ∈ Icc 0 s, ∀ x u v, (H₁.P t).g x u v =
    (H₂.P t).g (map x) (fderiv ℝ map x u) (fderiv ℝ map x v)
  lapse : ∀ t ∈ Icc 0 s, ∀ x, H₁.n (t,x) = H₂.n (t,map x)
  connection : ∀ t ∈ Icc 0 s, ∀ x v, fderiv ℝ map x (H₁.A (t,x) v) =
    H₂.A (t,map x) (fderiv ℝ map x v)

namespace Relabel

variable {H₁ : PlaneEnergy K₁ s} {H₂ : PlaneEnergy K₂ s} (φ : Relabel H₁ H₂) {r : ℕ}
    {F₁ F₂ : SlabField 0 r} {z : Base} {t : ℝ}

/-- The isometry of the sections at one time. -/
def iso (ht : t ∈ Icc 0 s) : PlaneIso (H₁.P t) (H₂.P t) := ⟨φ.map,φ.metric t ht⟩

/-- The change of labels on the closed strip. -/
def lift (z : Base) : Base := (z.1,φ.map z.2)

/-- `F₁` is the pullback of `F₂` on the closed strip. -/
def Rel (F₁ F₂ : SlabField 0 r) : Prop := ∀ z ∈ strip s, ∀ v : Fin r → X,
  form (F₁ z) v = form (F₂ (φ.lift z)) (fun i => fderiv ℝ φ.map z.2 (v i))

theorem lift_mem (hz : z ∈ strip s) : φ.lift z ∈ strip s := ⟨hz.1,mem_univ _⟩

theorem lift_measurable : Measurable φ.lift :=
  measurable_fst.prodMk (φ.map.continuous.measurable.comp measurable_snd)

variable {φ}

/-- Corresponding fields have the same length at corresponding points. -/
theorem Rel.length (h : φ.Rel F₁ F₂) (hz : z ∈ strip s) :
    H₁.length F₁ z = H₂.length F₂ (φ.lift z) := by
  obtain ⟨c,hc⟩ := (H₁.P z.1).riemannian.exists_ortho z.2
  let q : Fin (finrank ℝ X) ≃ Fin 2 := finCongr (by simp [X])
  let b : Fin 2 → X := fun i => c (q.symm i)
  have h₁ : ∀ i j, (H₁.P z.1).g z.2 (b i) (b j) = if i = j then 1 else 0 := fun i j =>
    (hc (q.symm i) (q.symm j)).trans (by simp only [q.symm.injective.eq_iff])
  have h₂ : ∀ i j, (H₂.P (φ.lift z).1).g (φ.lift z).2 (fderiv ℝ φ.map z.2 (b i))
      (fderiv ℝ φ.map z.2 (b j)) = if i = j then 1 else 0 := fun i j =>
    (φ.metric z.1 hz.1 z.2 (b i) (b j)).symm.trans (h₁ i j)
  have he : H₁.length F₁ z ^ 2 = H₂.length F₂ (φ.lift z) ^ 2 := by
    refine (length_basis (H := H₁) (F₁ z) h₁).trans (Eq.trans ?_
      (length_basis (H := H₂) (F₂ (φ.lift z)) h₂).symm)
    exact Finset.sum_congr rfl fun w _ => by rw [h z hz]; rfl
  exact (pow_left_inj₀ (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) two_ne_zero).mp he

private theorem Rel.pull (h : φ.Rel F₁ F₂) (ht : t ∈ Icc 0 s) (x : X) :
    F₁ (t,x) = IsometricPullback.pull (E := X) (M := X) (N := X) φ.map (fun y => F₂ (t,y)) x := by
  apply (covariantEquiv X r).injective
  ext v
  refine (h (t,x) ⟨ht,mem_univ _⟩ v).trans ?_
  change covariantEquiv X r (F₂ (t,φ.map x)) _ = _
  rw [Tensor.covariant_apply _ Fin.elim0]
  refine Eq.trans ?_ (Tensor.covariant_apply _ Fin.elim0 _).symm
  refine Eq.trans ?_ (IsometricPullback.evaluate (E := X) (M := X) (N := X) φ.map
    (fun y => F₂ (t,y)) x Fin.elim0 v).symm
  refine congrArg₂ (fun a b => Tensor.evaluate a b (F₂ (t,φ.map x)))
    (funext fun i : Fin 0 => i.elim0) (funext fun i => ?_)
  change _ = mfderiv 𝓘(ℝ,X) 𝓘(ℝ,X) φ.map x (v i)
  rw [mfderiv_eq_fderiv]
  rfl

private theorem Rel.of_pull {G₁ G₂ : SlabField 0 r} (h : ∀ t ∈ Icc 0 s, ∀ x, G₁ (t,x) =
    IsometricPullback.pull (E := X) (M := X) (N := X) φ.map (fun y => G₂ (t,y)) x) :
    φ.Rel G₁ G₂ := by
  intro z hz v
  change covariantEquiv X r (G₁ z) v = covariantEquiv X r (G₂ (φ.lift z)) _
  rw [Tensor.covariant_apply _ Fin.elim0,Tensor.covariant_apply _ Fin.elim0,h z.1 hz.1 z.2]
  refine (IsometricPullback.evaluate (E := X) (M := X) (N := X) φ.map
    (fun y => G₂ (z.1,y)) z.2 Fin.elim0 v).trans ?_
  refine congrArg₂ (fun a b => Tensor.evaluate a b (G₂ (φ.lift z)))
    (funext fun i : Fin 0 => i.elim0) (funext fun i => ?_)
  change mfderiv 𝓘(ℝ,X) 𝓘(ℝ,X) φ.map z.2 (v i) = _
  rw [mfderiv_eq_fderiv]
  rfl

/-- The section gradients of corresponding fields correspond. -/
theorem Rel.gradient (h : φ.Rel F₁ F₂) (hF : Smooth s F₂) :
    φ.Rel (H₁.gradient F₁) (H₂.gradient F₂) := by
  refine Rel.of_pull fun t ht x => ?_
  have hB : Tensor.RegularOn basis ∞ (E := X) (M := X) (fun y => F₂ (t,y)) univ :=
    PlaneHodge.regular_univ (hF.slice ht)
  exact IsometricPullback.covariantDerivative_on (E := X) (M := X) (N := X) φ.map
    (H₁.P t).riemannian (H₂.P t).riemannian (funext fun x => by
      ext u v
      rw [inducedField_apply,mfderiv_eq_fderiv]
      exact (φ.metric t ht x u v).symm) basis isOpen_univ hB
    (A := fun y => F₁ (t,y)) (fun y _ => h.pull ht y) x (mem_univ _)

/-- The derivatives along the generator correspond. -/
theorem Rel.DL (h : φ.Rel F₁ F₂) (h₁ : Smooth s F₁) (h₂ : Smooth s F₂) :
    φ.Rel (H₁.DL F₁) (H₂.DL F₂) := by
  intro z hz v
  let L := fderiv ℝ φ.map z.2
  let w : Fin r → X := fun i => L (v i)
  have hd₁ := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin r => X) ℝ v).hasFDerivAt
    |>.comp_hasDerivWithinAt z.1 (time_form h₁ hz H₁.A)
  have hd₂ := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin r => X) ℝ w).hasFDerivAt
    |>.comp_hasDerivWithinAt z.1 (time_form h₂ (φ.lift_mem hz) H₂.A)
  have he : ∀ t ∈ Icc 0 s, form (F₁ (t,z.2)) v = form (F₂ (t,φ.map z.2)) w := fun t ht =>
    h (t,z.2) ⟨ht,mem_univ _⟩ v
  have hu := (uniqueDiffOn_Icc H₁.time.1 _ hz.1).eq_deriv _ hd₁
    (hd₂.congr (fun t ht => he t ht) (he _ hz.1))
  rw [ContinuousMultilinearMap.apply_apply,ContinuousMultilinearMap.apply_apply,add_apply,add_apply,
    Chart.slotAction_apply,Chart.slotAction_apply] at hu
  have hs : ∑ i, form (F₁ z) (Function.update v i (H₁.A z (v i))) =
      ∑ i, form (F₂ (φ.lift z)) (Function.update w i (H₂.A (φ.lift z) (w i))) := by
    refine Finset.sum_congr rfl fun i _ => (h z hz _).trans ?_
    congr 1
    funext j
    by_cases hj : j = i
    · subst hj
      rw [Function.update_self,Function.update_self]
      exact φ.connection z.1 hz.1 z.2 (v j)
    · rw [Function.update_of_ne hj,Function.update_of_ne hj]
  rw [hs] at hu
  change form ((H₁.n z)⁻¹ • H₁.Dt F₁ z) v = form ((H₂.n (φ.lift z))⁻¹ • H₂.Dt F₂ (φ.lift z)) w
  rw [form_smul,form_smul,φ.lapse z.1 hz.1 z.2]
  exact congrArg _ (add_right_cancel hu)

variable (φ)

/-- The change of labels identifies the measures `n dt dA`. -/
theorem measure : MeasurePreserving φ.lift H₁.ν H₂.ν := by
  refine ⟨φ.lift_measurable,Measure.ext_of_lintegral _ fun f hf => ?_⟩
  rw [lintegral_map hf φ.lift_measurable]
  refine (H₁.lintegral_nu (hf.comp φ.lift_measurable)).trans (Eq.trans ?_ (H₂.lintegral_nu hf).symm)
  refine lintegral_congr_ae ((ae_restrict_mem measurableSet_Icc).mono fun t ht => ?_)
  have hp := (φ.iso ht).preserving.lintegral_comp_emb (φ.iso ht).embedding
    fun y => ENNReal.ofReal (H₂.n (t,y)) * f (t,y)
  refine Eq.trans (lintegral_congr fun y => ?_) hp
  rw [φ.lapse t ht y]
  rfl

variable {φ}

/-- **Energies in two systems of labels.** Corresponding smooth fields have the same energy. -/
theorem Rel.energy (h : φ.Rel F₁ F₂) (h₁ : Smooth s F₁) (h₂ : Smooth s F₂) :
    H₁.E F₁ = H₂.E F₂ := by
  have hb {q : ℕ} {G₁ G₂ : SlabField 0 q} (hG : φ.Rel G₁ G₂) (hs : Smooth s G₂) :
      eLpNorm (H₁.length G₁) 2 H₁.ν = eLpNorm (H₂.length G₂) 2 H₂.ν := by
    have hm : AEStronglyMeasurable (H₂.length G₂) H₂.ν := by
      have h : AEStronglyMeasurable (H₂.length G₂) (slab s) := by
        rw [WeightedSlab.slab_eq]
        exact (H₂.length_continuous hs).aestronglyMeasurable
          (measurableSet_Icc.prod MeasurableSet.univ)
      exact (h.mono_ac (withDensity_absolutelyContinuous _ _)).mono_ac
        (withDensity_absolutelyContinuous _ _)
    rw [← eLpNorm_comp_measurePreserving hm φ.measure]
    refine eLpNorm_congr_ae ?_
    have h : ∀ᵐ z ∂slab s, z ∈ strip s := by
      rw [WeightedSlab.slab_eq]
      exact ae_restrict_mem (measurableSet_Icc.prod MeasurableSet.univ)
    exact (withDensity_absolutelyContinuous _ _).ae_le
      ((withDensity_absolutelyContinuous _ _).ae_le (h.mono fun z hz => hG.length hz))
  have h₀ : (0 : ℝ) ∈ Icc 0 s := left_mem_Icc.mpr H₁.time.1.le
  have hc (p : ℝ≥0∞) : H₁.cap F₁ p = H₂.cap F₂ p := by
    have hm : AEStronglyMeasurable (fun x => H₂.length F₂ (0,x)) (H₂.area 0) :=
      ((H₂.length_continuous h₂).comp_continuous (Continuous.prodMk_right (0:ℝ))
        fun x => ⟨h₀,mem_univ _⟩).aestronglyMeasurable
    refine Eq.trans ?_ (eLpNorm_comp_measurePreserving hm (φ.iso h₀).preserving)
    exact congrArg (eLpNorm · p (H₁.area 0)) (funext fun x => h.length ⟨h₀,mem_univ _⟩)
  change eLpNorm (H₁.length F₁) 2 H₁.ν + eLpNorm (H₁.length (H₁.gradient F₁)) 2 H₁.ν +
    eLpNorm (H₁.length (H₁.DL F₁)) 2 H₁.ν + H₁.cap F₁ 2 + H₁.cap F₁ 4 =
    eLpNorm (H₂.length F₂) 2 H₂.ν + eLpNorm (H₂.length (H₂.gradient F₂)) 2 H₂.ν +
      eLpNorm (H₂.length (H₂.DL F₂)) 2 H₂.ν + H₂.cap F₂ 2 + H₂.cap F₂ 4
  rw [hb h h₂,hb (h.gradient h₂) (H₂.gradient_smooth h₂),hb (h.DL h₁ h₂) (H₂.DL_smooth h₂),hc,hc]

end Relabel
end Curvature.Optical.PlaneEnergy
