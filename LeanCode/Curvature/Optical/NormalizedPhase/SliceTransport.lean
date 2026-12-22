import Curvature.Optical.NormalizedPhase.AngleInverse
import Curvature.Optical.NormalizedPhase.Labels
import Curvature.Optical.NormalizedPhase.Ray

/-!
# Transport of the global slice coordinates

Lemma `st:fd119-1:slice-transport`. The phase and its angular derivatives are constant along
the flow of `nV`, so `Φ_t ∘ F_t = Φ₀`. A smooth family of slice diffeomorphisms on `I` is a
`SliceDiffeo`, with smoothness by local extensions at the caps for the map and for its inverse.
On an open set of angles the inverse is smooth jointly with the angle by the local inverse
lemma with parameters, and `F_t = Φ_t⁻¹ ∘ Φ₀`, `F_t⁻¹ = Φ₀⁻¹ ∘ Φ_t` gives the same for the flow.
-/

open Filter Set Manifold
open scoped Curvature.Optical.Slab ContDiff Manifold Topology RealInnerProductSpace
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxSynthPendingDepth 3

namespace Curvature.Optical

/-- A diffeomorphism of `I × X` and `I × Y` which preserves time, given by its slice maps and
their inverses, both smooth up to the caps. -/
structure SliceDiffeo {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (I : Set ℝ) (Φ : ℝ × X → Y) (Θ : ℝ × Y → X) :
    Prop where
  smooth : Slab.Smooth I Φ
  inverse_smooth : Slab.Smooth I Θ
  left : ∀ t ∈ I, ∀ x, Θ (t,Φ (t,x)) = x
  right : ∀ t ∈ I, ∀ y, Φ (t,Θ (t,y)) = y

namespace SliceDiffeo

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] {I : Set ℝ} {Φ : ℝ × X → Y} {Θ : ℝ × Y → X} (h : SliceDiffeo I Φ Θ)
include h

theorem symm : SliceDiffeo I Θ Φ := ⟨h.inverse_smooth,h.smooth,h.right,h.left⟩

/-- The diffeomorphism of a slice. -/
theorem slice {t : ℝ} (ht : t ∈ I) : ∃ e : X ≃ₘ[ℝ] Y, (∀ x, e x = Φ (t,x)) ∧
    ∀ y, e.symm y = Θ (t,y) :=
  ⟨{ toFun := fun x => Φ (t,x)
     invFun := fun y => Θ (t,y)
     left_inv := h.left t ht
     right_inv := h.right t ht
     contMDiff_toFun := (h.smooth.spatial ht).contMDiff
     contMDiff_invFun := (h.inverse_smooth.spatial ht).contMDiff },fun _ => rfl,fun _ => rfl⟩

/-- The maps on the products are inverse bijections. -/
theorem total : MapsTo (fun p : ℝ × X => (p.1,Φ p)) (Slab.side I X) (Slab.side I Y) ∧
    MapsTo (fun p : ℝ × Y => (p.1,Θ p)) (Slab.side I Y) (Slab.side I X) ∧
    InvOn (fun p : ℝ × Y => (p.1,Θ p)) (fun p : ℝ × X => (p.1,Φ p))
      (Slab.side I X) (Slab.side I Y) :=
  ⟨fun _ hp => ⟨hp.1,mem_univ _⟩,fun _ hp => ⟨hp.1,mem_univ _⟩,
    fun p hp => Prod.ext rfl (h.left p.1 hp.1 p.2),fun p hp => Prod.ext rfl (h.right p.1 hp.1 p.2)⟩

theorem differentiable {t : ℝ} (ht : t ∈ I) : Differentiable ℝ (fun x => Φ (t,x)) ∧
    Differentiable ℝ fun y => Θ (t,y) :=
  ⟨(h.smooth.spatial ht).differentiable (by simp),
    (h.inverse_smooth.spatial ht).differentiable (by simp)⟩

end SliceDiffeo

theorem PrefixFlow.slices {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {I : Set ℝ}
    {Y : ℝ × E → E} {F G : ℝ × E → E} (h : PrefixFlow I Y F G) : SliceDiffeo I F G :=
  ⟨h.smooth,h.inverse_smooth,h.left,h.right⟩

namespace NormalizedPhase

open Angular (Sphere Space planeAt)
open NormalData (Event Family Ψ)

variable {τ m : ℝ} {I : Set ℝ} {P : Product τ m I} {U : Family} {θ : Sphere}
    {F G : Event → Space}

/-- The optical map of a slice in the notation of the normalized phase. -/
theorem optical_map (P : Product τ m I) (U : Family) (t : ℝ) (θ : Sphere) (x : Space) :
    Ψ U t θ x = WithLp.toLp 2 (U (t,x,θ),P.f U (t,x) θ) := rfl

theorem labelIso_map (P : Product τ m I) (U : Family) (e : AngularBasis θ) (t : ℝ) (x : Space) :
    labelIso e (Ψ U t θ x) =
      WithLp.toLp 2 ![U (t,x,θ),P.f U (t,x) θ (e 0),P.f U (t,x) θ (e 1)] := labelIso_apply e _

section Ray

variable (h : Phase P U) (hF : PrefixFlow I (P.velocity U θ) F G) {t : ℝ} (ht : t ∈ I)
include hF ht

theorem ray_constant {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {f : Event → W}
    (hf : ContDiffOn ℝ ∞ f P.slab) (h0 : ∀ p ∈ P.slab, P.along U p θ f = 0) (x₀ : Space) :
    f (t,F (t,x₀)) = f (0,x₀) := by
  have hz : (0:ℝ) ∈ I := Prefix.zero_mem P.time.1 P.interval
  have hd (s : ℝ) (hs : s ∈ I) : HasDerivWithinAt (fun s => f (ray F x₀ s)) 0 I s := by
    have hr := ray_deriv hF x₀ hf hs
    rwa [h0 _ (ray_mem x₀ P F hs),smul_zero] at hr
  have hk := (convex_iff_ordConnected.mpr P.window.interval).is_const_of_fderivWithin_eq_zero
    (𝕜 := ℝ) (f := fun s => f (ray F x₀ s))
    (fun s hs => (hd s hs).differentiableWithinAt) (fun s hs => by
      rw [(hd s hs).hasFDerivWithinAt.fderivWithin
        (Time.uniqueDiff P.window.interval P.window.nontrivial s hs)]
      ext
      simp) ht hz
  refine hk.trans ?_
  rw [ray_zero hF]

include h

/-- The labels are constant along the rays, `Φ_t ∘ F_t = Φ₀`. -/
theorem labels_constant (x₀ : Space) : Ψ U t θ (F (t,x₀)) = Ψ U 0 θ x₀ := by
  rw [optical_map P,optical_map P]
  refine congrArg (WithLp.toLp 2) (Prod.ext ?_ (ContinuousLinearMap.ext fun v => ?_))
  · exact ray_constant (f := fun q => U (q.1,q.2,θ)) hF ht (h.smooth_on θ)
      (fun p hp => h.dU_L hp θ) x₀
  · exact ray_constant hF ht (h.smooth_f θ v) (fun p hp => h.along_f hp θ v) x₀

/-- `Φ_t = Φ₀ ∘ F_t⁻¹`. -/
theorem labels_transport (x : Space) : Ψ U t θ x = Ψ U 0 θ (G (t,x)) := by
  rw [← labels_constant h hF ht,hF.right t ht]

end Ray

private theorem triple_smooth :
    ContDiff ℝ ∞ fun z : ℝ × ℝ × ℝ => (WithLp.toLp 2 ![z.1,z.2.1,z.2.2] : Space) := by
  refine contDiff_euclidean.mpr fun i => ?_
  fin_cases i
  · exact contDiff_fst
  · exact contDiff_fst.comp contDiff_snd
  · exact contDiff_snd.comp contDiff_snd

/-- The slice maps in a smooth frame are smooth in time, space and angle. -/
theorem Phase.smooth_labels (h : Phase P U) {O : Set Sphere} {e : ∀ θ : Sphere, AngularBasis θ}
    (he : SmoothFrame O e) :
    SmoothAngles I O fun z => labelIso (e z.2.2) (Ψ U z.1 z.2.2 z.2.1) :=
  (((h.smooth_angles O).pair ((h.smooth_label he 0).pair (h.smooth_label he 1))).map
    triple_smooth).congr he.isOpen fun t _ x θ _ => labelIso_map P U (e θ) t x

/-- At a fixed angle the slice maps are smooth in time and space, up to the caps. -/
theorem Phase.smooth_map (h : Phase P U) (θ : Sphere) :
    Slab.Smooth I fun p : Event => Ψ U p.1 θ p.2 := by
  obtain ⟨O,e,hθ,he⟩ := exists_smoothFrame θ
  have hs := smooth_postcomp ((h.smooth_labels he).fixed hθ) isOpen_univ
    (fun _ _ => mem_univ _) (labelIso (e θ)).symm.toContinuousLinearEquiv.contDiff.contDiffOn
  exact fun p hp => (hs p hp).congr (.of_forall fun q =>
    (labelIso (e θ)).symm_apply_apply (Ψ U q.1 θ q.2))

/-- Transport of the slice coordinates at a fixed angle. If `Φ₀` is a diffeomorphism then every
`Φ_t = Φ₀ ∘ F_t⁻¹` is one, and `(t,x) ↦ (t,Φ_t(x))` is a diffeomorphism of `I × ℝ³` onto
`I × E_ω` including the caps, with inverse `(t,z) ↦ (t,F_t(Φ₀⁻¹(z)))`. -/
theorem slice_transport (h : Phase P U) (hF : PrefixFlow I (P.velocity U θ) F G)
    {e : Space ≃ₘ[ℝ] PhaseSpace θ} (h0 : ⇑e = Ψ U 0 θ) :
    (∀ t ∈ I, ∀ x, Ψ U t θ x = Ψ U 0 θ (G (t,x))) ∧
    (∀ t ∈ I, ∃ e : Space ≃ₘ[ℝ] PhaseSpace θ, ⇑e = Ψ U t θ) ∧
    SliceDiffeo I (fun p : Event => Ψ U p.1 θ p.2) (fun p => F (p.1,e.symm p.2)) := by
  have hs : SliceDiffeo I (fun p : Event => Ψ U p.1 θ p.2) (fun p => F (p.1,e.symm p.2)) := by
    refine ⟨h.smooth_map θ,?_,fun t ht x => ?_,fun t ht y => ?_⟩
    · rintro ⟨t,y⟩ ⟨ht,_⟩
      have he : Slab.Germ I (fun p : ℝ × PhaseSpace θ => e.symm p.2) (t,y) :=
        ⟨univ,_,isOpen_univ,mem_univ _,
          (e.symm.contDiff.comp contDiff_snd).contDiffOn,.rfl⟩
      exact Slab.Germ.substitute (f := F) (a := fun p : ℝ × PhaseSpace θ => e.symm p.2)
        (hF.smooth (t,e.symm y) ⟨ht,mem_univ _⟩) he ⟨ht,mem_univ _⟩ Subset.rfl
    · change F (t,e.symm (Ψ U t θ x)) = x
      rw [labels_transport h hF ht,← h0,e.symm_apply_apply,hF.right t ht]
    · change Ψ U t θ (F (t,e.symm y)) = y
      rw [labels_constant h hF ht,← h0,e.apply_symm_apply]
  refine ⟨fun t ht x => labels_transport h hF ht x,fun t ht => ?_,hs⟩
  obtain ⟨a,ha,-⟩ := hs.slice ht
  exact ⟨a,funext ha⟩

/-- Inverse slice maps in a smooth frame are smooth in time, space and angle. -/
theorem Phase.smooth_inverse_labels (h : Phase P U) {O : Set Sphere}
    {e : ∀ θ : Sphere, AngularBasis θ} (he : SmoothFrame O e)
    {X : ∀ θ : Sphere, ℝ × PhaseSpace θ → Space}
    (hX : ∀ θ ∈ O, SliceDiffeo I (fun p : Event => Ψ U p.1 θ p.2) (X θ)) :
    SmoothAngles I O fun z => X z.2.2 (z.1,(labelIso (e z.2.2)).symm z.2.1) := by
  refine (h.smooth_labels he).inverse he.isOpen (fun t ht θ hθ => ?_)
    (fun t ht θ hθ x => ?_) fun t ht θ hθ y => ?_
  · exact ((hX θ hθ).differentiable ht).2.comp
      (labelIso (e θ)).symm.toContinuousLinearEquiv.differentiable
  · exact (congrArg (fun y => X θ (t,y)) ((labelIso (e θ)).symm_apply_apply _)).trans
      ((hX θ hθ).left t ht x)
  · exact (congrArg (labelIso (e θ)) ((hX θ hθ).right t ht _)).trans
      ((labelIso (e θ)).apply_symm_apply y)

/-- The flow and its inverse near an angle, in terms of the slice maps. -/
theorem Phase.smooth_flow_angles (h : Phase P U) {O : Set Sphere}
    {e : ∀ θ : Sphere, AngularBasis θ} (he : SmoothFrame O e)
    {X : ∀ θ : Sphere, ℝ × PhaseSpace θ → Space}
    (hX : ∀ θ ∈ O, SliceDiffeo I (fun p : Event => Ψ U p.1 θ p.2) (X θ))
    {F G : Sphere → Event → Space} (hF : ∀ θ ∈ O, PrefixFlow I (P.velocity U θ) (F θ) (G θ)) :
    SmoothAngles I O (fun z => F z.2.2 (z.1,z.2.1)) ∧
    SmoothAngles I O fun z => G z.2.2 (z.1,z.2.1) := by
  have hz : (0:ℝ) ∈ I := Prefix.zero_mem P.time.1 P.interval
  have hM := h.smooth_labels he
  have hN := h.smooth_inverse_labels he hX
  have hs (θ : Sphere) (y : PhaseSpace θ) (t : ℝ) :
      X θ (t,(labelIso (e θ)).symm (labelIso (e θ) y)) = X θ (t,y) :=
    congrArg (fun y => X θ (t,y)) ((labelIso (e θ)).symm_apply_apply y)
  refine ⟨(hN.substitute (hM.freeze hz)).congr he.isOpen fun t ht x θ hθ => ?_,
    ((hN.freeze hz).substitute hM).congr he.isOpen fun t ht x θ hθ => ?_⟩
  · refine ((hs θ _ t).trans ?_).symm
    rw [← labels_constant h (hF θ hθ) ht x]
    exact (hX θ hθ).left t ht _
  · refine ((hs θ _ 0).trans ?_).symm
    rw [labels_transport h (hF θ hθ) ht x]
    exact (hX θ hθ).left 0 hz _

/-- Joint smoothness in the angle. If `Φ₀` is a diffeomorphism for every angle in the open set O,
then near each angle of O there is a smooth orthonormal frame, in every such frame the slice
maps and their inverses are smooth in time, space and angle up to the caps, and so are the flow
of `nV` and its inverse. -/
theorem slice_transport_angles (h : Phase P U) {O : Set Sphere} (hO : IsOpen O)
    (h0 : ∀ θ ∈ O, ∃ e : Space ≃ₘ[ℝ] PhaseSpace θ, ⇑e = Ψ U 0 θ) {F G : Sphere → Event → Space}
    (hF : ∀ θ ∈ O, PrefixFlow I (P.velocity U θ) (F θ) (G θ)) :
    (∀ θ ∈ O, ∃ (O' : Set Sphere) (e : ∀ θ : Sphere, AngularBasis θ),
      θ ∈ O' ∧ O' ⊆ O ∧ SmoothFrame O' e) ∧
    (∃ X : ∀ θ : Sphere, ℝ × PhaseSpace θ → Space,
      (∀ θ ∈ O, SliceDiffeo I (fun p : Event => Ψ U p.1 θ p.2) (X θ)) ∧
      ∀ O' ⊆ O, ∀ e : ∀ θ : Sphere, AngularBasis θ, SmoothFrame O' e →
        SmoothAngles I O' (fun z => labelIso (e z.2.2) (Ψ U z.1 z.2.2 z.2.1)) ∧
        SmoothAngles I O' fun z => X z.2.2 (z.1,(labelIso (e z.2.2)).symm z.2.1)) ∧
    SmoothAngles I O (fun z => F z.2.2 (z.1,z.2.1)) ∧
    SmoothAngles I O fun z => G z.2.2 (z.1,z.2.1) := by
  have hf (θ : Sphere) (hθ : θ ∈ O) : ∃ (O' : Set Sphere) (e : ∀ θ : Sphere, AngularBasis θ),
      θ ∈ O' ∧ O' ⊆ O ∧ SmoothFrame O' e := by
    obtain ⟨O',e,h1,h2⟩ := exists_smoothFrame θ
    exact ⟨O' ∩ O,e,⟨h1,hθ⟩,inter_subset_right,h2.isOpen.inter hO,
      fun i => (h2.smooth i).mono inter_subset_left⟩
  have hD (θ : Sphere) : ∃ X : ℝ × PhaseSpace θ → Space, θ ∈ O →
      SliceDiffeo I (fun p : Event => Ψ U p.1 θ p.2) X := by
    by_cases hθ : θ ∈ O
    · obtain ⟨e,he⟩ := h0 θ hθ
      exact ⟨_,fun _ => (slice_transport h (hF θ hθ) he).2.2⟩
    · exact ⟨0,fun hn => (hθ hn).elim⟩
  choose X hX using hD
  refine ⟨hf,⟨X,hX,fun O' hs e he => ⟨h.smooth_labels he,
    h.smooth_inverse_labels he fun θ hθ => hX θ (hs hθ)⟩⟩,?_⟩
  have hflow (θ : Sphere) (hθ : θ ∈ O) : ∃ O' : Set Sphere, θ ∈ O' ∧
      SmoothAngles I O' (fun z => F z.2.2 (z.1,z.2.1)) ∧
      SmoothAngles I O' fun z => G z.2.2 (z.1,z.2.1) := by
    obtain ⟨O',e,h1,h2,he⟩ := hf θ hθ
    exact ⟨O',h1,h.smooth_flow_angles he (fun ν hν => hX ν (h2 hν)) fun ν hν => hF ν (h2 hν)⟩
  refine ⟨fun ξ hξ t ht x θ hs hθ => ?_,fun ξ hξ t ht x θ hs hθ => ?_⟩
  · obtain ⟨O',h1,h2,-⟩ := hflow θ hθ
    exact h2 ξ hξ t ht x θ hs h1
  · obtain ⟨O',h1,-,h2⟩ := hflow θ hθ
    exact h2 ξ hξ t ht x θ hs h1

end NormalizedPhase

end Curvature.Optical
