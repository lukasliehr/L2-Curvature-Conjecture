import Curvature.Aggregation.PrefixHeat.CutEstimates

/-!
# Regularity and supports of the compact scalar

The last assertions of Lemma `st:fd147-3:cut-heat`. The functions `f_r = χ₀τ(b-1)^r` and `Lf_r` of
a signed prefix are jointly smooth in the position, the time and the angle on the closed slab,
through both time faces. Every point outside the closed support of `χ₀` has an open spatial
neighbourhood on which they vanish for all times and angles. Hence the derivatives of all orders in
position, time and angle vanish outside `supp χ₀`, with one-sided time derivatives at the time
faces.
-/

open Filter MeasureTheory Set
open scoped ContDiff Manifold Topology
noncomputable section
set_option synthInstance.maxSize 3072

namespace Curvature.Aggregation

open Angular (ChartPlane Space Sphere)
open IsManifold (chart_mem_maximalAtlas maximalAtlas)
open Optical Optical.AngularGeometry Optical.AngularGeometry.NormalSlab
open Slab (side)

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c}
    {p : Initial.Annulus.Parameters A}

/-- A function of the event and the angle in the global spatial labels and a chart of the angles. -/
def inAngles (ψ : OpenPartialHomeomorph Sphere ChartPlane) (F : ℝ × Space → Sphere → ℝ)
    (z : (ℝ × Space) × ChartPlane) : ℝ := F z.1 (ψ.symm z.2)

/-- The closed slab `[0,S] × ℝ³` times the image of a chart of the angles. -/
def angularBox (S : ℝ) (ψ : OpenPartialHomeomorph Sphere ChartPlane) :
    Set ((ℝ × Space) × ChartPlane) := (Icc 0 S ×ˢ univ) ×ˢ ψ.target

/-- The regularity and support assertions for `f_r` and `Lf_r`. -/
structure SignedPrefix.CutRegular {C : PrefixChoices p} {S η : ℝ} (X : SignedPrefix C S η) :
    Prop where
  /-- Joint smoothness in all product charts of the space and of the angles, up to both faces. -/
  joint : ∀ r, X.phase.JointFunction (X.f r) ∧ X.phase.JointFunction (X.symbolRate r)
  /-- Joint smoothness in the position, the time and the angle in the global spatial labels. -/
  smooth : ∀ (r : ℕ), ∀ ψ ∈ maximalAtlas 𝓘(ℝ,ChartPlane) ∞ Sphere,
    ContDiffOn ℝ ∞ (inAngles ψ (X.f r)) (angularBox S ψ) ∧
      ContDiffOn ℝ ∞ (inAngles ψ (X.symbolRate r)) (angularBox S ψ)
  /-- Off the closed support of `χ₀` both functions vanish near the point at all times and
  angles. -/
  near : ∀ x ∉ tsupport C.χ₀, ∀ᶠ y in 𝓝 x, ∀ (r : ℕ), ∀ t ∈ Icc 0 S, ∀ θ,
    X.f r (t,y) θ = 0 ∧ X.symbolRate r (t,y) θ = 0
  /-- Off the closed support of `χ₀` the derivatives of all orders vanish. -/
  jets : ∀ (r n : ℕ) (ψ : OpenPartialHomeomorph Sphere ChartPlane), ∀ z ∈ angularBox S ψ,
    z.1.2 ∉ tsupport C.χ₀ →
      iteratedFDerivWithin ℝ n (inAngles ψ (X.f r)) (angularBox S ψ) z = 0 ∧
        iteratedFDerivWithin ℝ n (inAngles ψ (X.symbolRate r)) (angularBox S ψ) z = 0

namespace PrefixHeat

section Joint
variable {J : Time.Domain} {D : NormalSlab J Space Space} (P : SpherePhase D)

/-- A smooth function of the position is jointly smooth. -/
theorem joint_position {g : Space → ℝ} (hg : ContDiff ℝ ∞ g) :
    P.JointFunction fun p _ => g p.2 := fun χ hχ ψ hψ => by
  have h₁ : ContDiffOn ℝ ∞ χ.symm χ.target :=
    contMDiffOn_iff_contDiffOn.mp (contMDiffOn_symm_of_mem_maximalAtlas hχ)
  exact (hg.comp_contDiffOn h₁).comp (contDiff_snd.comp contDiff_fst).contDiffOn
    fun q hq => hq.1.2.2

variable {P}

/-- A jointly smooth function in the global spatial labels. -/
theorem joint_global {F : ℝ × Space → Sphere → ℝ} (hF : P.JointFunction F)
    {ψ : OpenPartialHomeomorph Sphere ChartPlane}
    (hψ : ψ ∈ maximalAtlas 𝓘(ℝ,ChartPlane) ∞ Sphere) :
    ContDiffOn ℝ ∞ (inAngles ψ F) ((J.carrier ×ˢ univ) ×ˢ ψ.target) := by
  have hχ : OpenPartialHomeomorph.refl Space ∈ maximalAtlas 𝓘(ℝ,Space) ∞ Space :=
    chart_mem_maximalAtlas (I := 𝓘(ℝ,Space)) (0:Space)
  refine (hF _ hχ ψ hψ).mono fun z hz => ?_
  exact ⟨⟨hz.1,⟨mem_univ _,mem_univ _⟩⟩,hz.2,mem_univ _⟩

end Joint

variable {C : PrefixChoices p} {S η : ℝ} (X : SignedPrefix C S η)

/-- The symbols are jointly smooth, up to both time faces. -/
theorem joint_symbol (r : ℕ) : X.phase.JointFunction (X.f r) := fun χ hχ ψ hψ =>
  ((joint_position X.phase C.smooth χ hχ ψ hψ).mul (PhaseSlab.joint_tau X.phase χ hχ ψ hψ)).mul
    (((PhaseSlab.joint_b χ hχ ψ hψ).sub contDiffOn_const).pow r)

/-- The derivatives `Lf_r` are jointly smooth, up to both time faces. -/
theorem joint_symbolRate (r : ℕ) : X.phase.JointFunction (X.symbolRate r) :=
  Dispersive.Rays.joint_diff (joint_symbol X r) Dispersive.Rays.joint_L

/-- Near a point outside the closed support of the cutoff both functions vanish at all times of the
slab and all angles. -/
theorem symbols_near {x : Space} (hx : x ∉ tsupport C.χ₀) : ∀ᶠ y in 𝓝 x, ∀ (r : ℕ),
    ∀ t ∈ Icc 0 S, ∀ θ, X.f r (t,y) θ = 0 ∧ X.symbolRate r (t,y) θ = 0 := by
  have ho : (tsupport C.χ₀)ᶜ ∈ 𝓝 x := (isClosed_tsupport C.χ₀).isOpen_compl.mem_nhds hx
  have hz {y : Space} (hy : y ∉ tsupport C.χ₀) (r : ℕ) (t : ℝ) (θ : Sphere) :
      X.f r (t,y) θ = 0 := by
    change C.χ₀ y * X.tau (t,y) θ * (X.b (t,y) θ - 1) ^ r = 0
    rw [image_eq_zero_of_notMem_tsupport hy,zero_mul,zero_mul]
  filter_upwards [ho] with y hy r t _ θ
  refine ⟨hz hy r t θ,?_⟩
  have h₁ : (fun q : ℝ × Space => X.f r q θ) =ᶠ[𝓝[side (Icc 0 S) Space] (t,y)] fun _ => 0 := by
    have h₂ : ∀ᶠ q : ℝ × Space in 𝓝 (t,y), q.2 ∉ tsupport C.χ₀ :=
      continuous_snd.continuousAt.eventually
        ((isClosed_tsupport C.χ₀).isOpen_compl.mem_nhds hy)
    exact (h₂.filter_mono nhdsWithin_le_nhds).mono fun q hq => hz hq r q.1 θ
  change fderivWithin ℝ (fun q => X.f r q θ) (side (Icc 0 S) Space) (t,y) (X.L (t,y) θ) = 0
  rw [h₁.fderivWithin_eq (hz hy r t θ),fderivWithin_const_apply]
  rfl

/-- A function which vanishes near a position at all times and angles has vanishing derivatives of
all orders over that position. -/
theorem jets_zero {F : ℝ × Space → Sphere → ℝ} {ψ : OpenPartialHomeomorph Sphere ChartPlane}
    {z : (ℝ × Space) × ChartPlane} (hz : z ∈ angularBox S ψ)
    (hF : ∀ᶠ y in 𝓝 z.1.2, ∀ t ∈ Icc 0 S, ∀ θ, F (t,y) θ = 0) (n : ℕ) :
    iteratedFDerivWithin ℝ n (inAngles ψ F) (angularBox S ψ) z = 0 := by
  have h₁ : inAngles ψ F =ᶠ[𝓝[angularBox S ψ] z] fun _ => 0 := by
    have h₂ : ∀ᶠ w : (ℝ × Space) × ChartPlane in 𝓝 z,
        ∀ t ∈ Icc 0 S, ∀ θ, F (t,w.1.2) θ = 0 :=
      (continuous_snd.comp continuous_fst).continuousAt.eventually hF
    filter_upwards [self_mem_nhdsWithin,h₂.filter_mono nhdsWithin_le_nhds] with w hw hw'
    exact hw' w.1.1 hw.1.1 _
  rw [h₁.iteratedFDerivWithin_eq (hF.self_of_nhds z.1.1 hz.1.1 _) n,iteratedFDerivWithin_fun_zero]
  rfl

/-- The regularity and support assertions of `st:fd147-3:cut-heat` hold for every signed prefix. -/
theorem cutRegular : X.CutRegular where
  joint r := ⟨joint_symbol X r,joint_symbolRate X r⟩
  smooth r _ hψ := ⟨joint_global (joint_symbol X r) hψ,joint_global (joint_symbolRate X r) hψ⟩
  near _ hx := symbols_near X hx
  jets r n _ _ hz hx :=
    ⟨jets_zero hz ((symbols_near X hx).mono fun _ hy t ht θ => (hy r t ht θ).1) n,
      jets_zero hz ((symbols_near X hx).mono fun _ hy t ht θ => (hy r t ht θ).2) n⟩

end PrefixHeat

end Curvature.Aggregation
