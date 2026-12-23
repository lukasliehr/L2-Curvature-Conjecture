import Curvature.Aggregation.SpectralSum.Parametric

/-!
# Fields on a closed slab with a continuous spatial derivative

For Definition `st:fd147-1:operators`. A field on `[0,S] × ℝ³` is of the class used for the outputs
if it is continuous on the closed slab, differentiable in the space variable at every time, and if
its spatial differential is continuous on the closed slab. The frequency integral of an amplitude
which is smooth on `[0,S] × ℝ³ × 𝕊²` belongs to this class, and the spatial partial derivatives
pass under the integral at all times, including both caps.
-/

open Filter MeasureTheory Set Manifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Aggregation.SpectralSum

open Angular (Space Sphere)
open Optical.Lapse.FixedExterior (JointOn)
open Spectral (synthesis)
open Strichartz (radialPower)

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {S : ℝ}

/-- The closed slab `[0,S] × ℝ³`. -/
def closedSlab (S : ℝ) : Set (ℝ × Space) := Icc 0 S ×ˢ univ

theorem mem_closedSlab {x : ℝ × Space} : x ∈ closedSlab S ↔ x.1 ∈ Icc 0 S :=
  ⟨fun h => h.1,fun h => ⟨h,mem_univ _⟩⟩

theorem closedSlab_unique (hS : 0 < S) : UniqueDiffOn ℝ (closedSlab S) :=
  (uniqueDiffOn_Icc hS).prod uniqueDiffOn_univ

/-- Functions of `(t,x,ω)` which are smooth within the closed slab, jointly with the angle. -/
def SmoothAmp (S : ℝ) (a : ℝ × Space → Sphere → E) : Prop :=
  JointOn (closedSlab S) fun z : (ℝ × Space) × Sphere => a z.1 z.2

/-- The spatial differential at a fixed time. -/
def spaceD (f : ℝ × Space → E) (x : ℝ × Space) : Space →L[ℝ] E :=
  fderiv ℝ (fun y => f (x.1,y)) x.2

theorem spaceD_within {f : ℝ × Space → E} {x : ℝ × Space} (hx : x.1 ∈ Icc 0 S)
    (hf : DifferentiableWithinAt ℝ f (closedSlab S) x) : HasFDerivAt (fun y => f (x.1,y))
      ((fderivWithin ℝ f (closedSlab S) x).comp (.inr ℝ ℝ Space)) x.2 := by
  have h1 : HasFDerivAt (fun y : Space => (x.1,y)) (.inr ℝ ℝ Space) x.2 :=
    hasFDerivAt_prodMk_right _ _
  have h2 : HasFDerivWithinAt f (fderivWithin ℝ f (closedSlab S) x) (closedSlab S)
      ((fun y : Space => (x.1,y)) x.2) := hf.hasFDerivWithinAt
  exact hasFDerivWithinAt_univ.mp (h2.comp x.2 h1.hasFDerivWithinAt fun y _ => ⟨hx,mem_univ y⟩)

namespace SmoothAmp

variable {a : ℝ × Space → Sphere → E} {b : ℝ × Space → Sphere → F}

theorem continuousOn (ha : SmoothAmp S a) :
    ContinuousOn (fun z : (ℝ × Space) × Sphere => a z.1 z.2) (closedSlab S ×ˢ univ) :=
  JointOn.continuousOn ha

theorem congr {a' : ℝ × Space → Sphere → E} (ha : SmoothAmp S a)
    (h : ∀ x, x.1 ∈ Icc 0 S → ∀ θ, a' x θ = a x θ) : SmoothAmp S a' :=
  JointOn.congr ha fun x hx θ => h x hx.1 θ

theorem at_angle (ha : SmoothAmp S a) (θ : Sphere) :
    ContDiffOn ℝ ∞ (fun x => a x θ) (closedSlab S) := JointOn.at_angle ha θ

theorem differentiable (ha : SmoothAmp S a) {x : ℝ × Space} (hx : x.1 ∈ Icc 0 S) (θ : Sphere) :
    DifferentiableWithinAt ℝ (fun y => a y θ) (closedSlab S) x :=
  (ha.at_angle θ).differentiableOn (by simp) x ⟨hx,mem_univ _⟩

/-- A smooth amplitude is smooth in the space variable on every slice. -/
theorem slice (ha : SmoothAmp S a) {t : ℝ} (ht : t ∈ Icc 0 S) (θ : Sphere) :
    ContDiff ℝ ∞ fun y => a (t,y) θ := by
  rw [← contDiffOn_univ]
  exact (ha.at_angle θ).comp (f := fun y : Space => (t,y)) (by fun_prop)
    fun y _ => ⟨ht,mem_univ y⟩

theorem hasFDerivAt (ha : SmoothAmp S a) {x : ℝ × Space} (hx : x.1 ∈ Icc 0 S) (θ : Sphere) :
    HasFDerivAt (fun y => a (x.1,y) θ) (spaceD (fun y => a y θ) x) x.2 :=
  (spaceD_within hx (ha.differentiable hx θ)).differentiableAt.hasFDerivAt

/-- The spatial differential of a smooth amplitude is a smooth amplitude. -/
theorem spaceD (hS : 0 < S) (ha : SmoothAmp S a) :
    SmoothAmp S fun x θ => SpectralSum.spaceD (fun y => a y θ) x := by
  let T : (ℝ × Space →L[ℝ] E) →L[ℝ] (Space →L[ℝ] E) :=
    ContinuousLinearMap.precomp E (ContinuousLinearMap.inr ℝ ℝ Space)
  have hT : ContDiff ℝ ∞ fun L : ℝ × Space →L[ℝ] E => T L :=
    ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := ℝ × Space →L[ℝ] E) (F := Space →L[ℝ] E) T
  exact ((JointOn.within ha (closedSlab_unique hS)).post hT).congr fun x hx θ =>
    (spaceD_within hx.1 (ha.differentiable hx.1 θ)).fderiv

/-- The spatial derivative in a fixed direction is a smooth amplitude. -/
theorem direction (hS : 0 < S) (ha : SmoothAmp S a) (v : Space) :
    SmoothAmp S fun x θ => SpectralSum.spaceD (fun y => a y θ) x v := by
  have h : ContDiff ℝ ∞ fun L : Space →L[ℝ] E => L v := contDiff_id.clm_apply contDiff_const
  exact JointOn.post h (ha.spaceD hS)

theorem of_space {f : ℝ × Space → E} (hf : ContDiffOn ℝ ∞ f (closedSlab S)) :
    SmoothAmp S fun x _ => f x := Optical.Lapse.FixedExterior.jointOn_base hf

theorem const (e : E) : SmoothAmp S fun _ _ => e := of_space contDiffOn_const

theorem post {φ : E → F} (hφ : ContDiff ℝ ∞ φ) (ha : SmoothAmp S a) :
    SmoothAmp S fun x θ => φ (a x θ) := JointOn.post hφ ha

theorem pair (ha : SmoothAmp S a) (hb : SmoothAmp S b) : SmoothAmp S fun x θ => (a x θ,b x θ) :=
  JointOn.pair ha hb

theorem add {a' : ℝ × Space → Sphere → E} (ha : SmoothAmp S a) (hb : SmoothAmp S a') :
    SmoothAmp S fun x θ => a x θ + a' x θ := JointOn.add ha hb

theorem neg (ha : SmoothAmp S a) : SmoothAmp S fun x θ => -a x θ := JointOn.neg ha

theorem sum {ι : Type*} {s : Finset ι} {a : ι → ℝ × Space → Sphere → E}
    (ha : ∀ i ∈ s, SmoothAmp S (a i)) : SmoothAmp S fun x θ => ∑ i ∈ s, a i x θ :=
  JointOn.sum ha

theorem apply {L : ℝ × Space → Sphere → E →L[ℝ] F} (hL : SmoothAmp S L) (ha : SmoothAmp S a) :
    SmoothAmp S fun x θ => L x θ (a x θ) := JointOn.apply hL ha

theorem smul {c : ℝ × Space → Sphere → ℝ} (hc : SmoothAmp S c) (ha : SmoothAmp S a) :
    SmoothAmp S fun x θ => c x θ • a x θ :=
  JointOn.post (φ := fun w : ℝ × E => w.1 • w.2) (contDiff_fst.smul contDiff_snd)
    (JointOn.pair hc ha)

section Real

variable {a b : ℝ × Space → Sphere → ℝ}

theorem mul (ha : SmoothAmp S a) (hb : SmoothAmp S b) : SmoothAmp S fun x θ => a x θ * b x θ :=
  JointOn.mul ha hb

theorem pow (ha : SmoothAmp S a) (m : ℕ) : SmoothAmp S fun x θ => a x θ ^ m := JointOn.pow ha m

theorem inv (ha : SmoothAmp S a) (h : ∀ x, x.1 ∈ Icc 0 S → ∀ θ, a x θ ≠ 0) :
    SmoothAmp S fun x θ => (a x θ)⁻¹ := JointOn.inv ha fun x hx θ => h x hx.1 θ

/-- A real amplitude as a complex one. -/
theorem ofReal (ha : SmoothAmp S a) : SmoothAmp S fun x θ => (a x θ : ℂ) :=
  JointOn.post Complex.ofRealCLM.contDiff ha

end Real

/-- A smooth amplitude is bounded on the sphere, locally uniformly in the base point. -/
theorem bounded (ha : SmoothAmp S a) {x : ℝ × Space} (hx : x.1 ∈ Icc 0 S) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ y in 𝓝[closedSlab S] x, ∀ θ, ‖a y θ‖ ≤ C :=
  bounded_near ha.continuousOn ⟨hx,mem_univ _⟩

theorem fibre (ha : SmoothAmp S a) {x : ℝ × Space} (hx : x.1 ∈ Icc 0 S) : Continuous (a x) :=
  fibre_continuous ha.continuousOn ⟨hx,mem_univ _⟩

end SmoothAmp

/-! ### Outputs -/

/-- Fields which are continuous on the closed slab with a continuous spatial differential. -/
structure SpaceC1 (S : ℝ) (f : ℝ × Space → E) : Prop where
  continuousOn : ContinuousOn f (closedSlab S)
  differentiable : ∀ x : ℝ × Space, x.1 ∈ Icc 0 S → DifferentiableAt ℝ (fun y => f (x.1,y)) x.2
  derivative : ContinuousOn (spaceD f) (closedSlab S)

theorem SpaceC1.hasFDerivAt {f : ℝ × Space → E} (hf : SpaceC1 S f) {x : ℝ × Space}
    (hx : x.1 ∈ Icc 0 S) : HasFDerivAt (fun y => f (x.1,y)) (spaceD f x) x.2 :=
  (hf.differentiable x hx).hasFDerivAt

/-- On every slice such a field is of class `C¹`. -/
theorem SpaceC1.slice {f : ℝ × Space → E} (hf : SpaceC1 S f) {t : ℝ} (ht : t ∈ Icc 0 S) :
    ContDiff ℝ 1 fun y => f (t,y) := by
  refine contDiff_one_iff_fderiv.mpr ⟨fun y => hf.differentiable (t,y) ht,?_⟩
  exact hf.derivative.comp_continuous (f := fun y : Space => (t,y)) (by fun_prop)
    fun y => ⟨ht,mem_univ y⟩

section Synthesis

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] {φ : ℝ × Space → Sphere → ℝ}
    {a : ℝ × Space → Sphere → V} {g : Space → ℂ}

theorem SmoothAmp.at_time {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {b : ℝ × Space → Sphere → Y} (hb : SmoothAmp S b) {t : ℝ} (ht : t ∈ Icc 0 S) :
    Continuous fun z : Space × Sphere => b (t,z.1) z.2 :=
  hb.continuousOn.comp_continuous (f := fun z : Space × Sphere => ((t,z.1),z.2))
    (by fun_prop) fun z => ⟨⟨ht,mem_univ _⟩,mem_univ _⟩

/-- The frequency integral of a smooth amplitude is continuous with a continuous spatial
differential on the closed slab, and the spatial derivatives pass under the integral. -/
theorem synthesis_slab (hS : 0 < S) (hφ : SmoothAmp S φ) (ha : SmoothAmp S a)
    (h0 : Integrable g volume) (h1 : Integrable (radialPower 1 g) volume) :
    SpaceC1 S (fun x => synthesis (φ x) (a x) g) ∧ ∀ x : ℝ × Space, x.1 ∈ Icc 0 S → ∀ v : Space,
      spaceD (fun x => synthesis (φ x) (a x) g) x v =
        synthesis (φ x) (fun θ => spaceD (fun y => a y θ) x v) g + Complex.I • synthesis (φ x)
          (fun θ => ((spaceD (fun y => φ y θ) x v : ℝ) : ℂ) • a x θ) (radialPower 1 g) := by
  have hd (x : ℝ × Space) (hx : x.1 ∈ Icc 0 S) := synthesis_hasFDerivAt
    (φ := fun y θ => φ (x.1,y) θ) (a := fun y θ => a (x.1,y) θ)
    (φ' := fun y θ => spaceD (fun y => φ y θ) (x.1,y))
    (a' := fun y θ => spaceD (fun y => a y θ) (x.1,y))
    (hφ.at_time hx) (ha.at_time hx) ((hφ.spaceD hS).at_time hx) ((ha.spaceD hS).at_time hx) h0 h1
    (fun y θ => hφ.hasFDerivAt (x := (x.1,y)) hx θ)
    (fun y θ => ha.hasFDerivAt (x := (x.1,y)) hx θ) x.2
  have he (x : ℝ × Space) (hx : x.1 ∈ Icc 0 S) (v : Space) :
      spaceD (fun x => synthesis (φ x) (a x) g) x v =
        synthesis (φ x) (fun θ => spaceD (fun y => a y θ) x v) g + Complex.I • synthesis (φ x)
          (fun θ => ((spaceD (fun y => φ y θ) x v : ℝ) : ℂ) • a x θ) (radialPower 1 g) := by
    obtain ⟨L,hL,hv⟩ := hd x hx
    rw [spaceD,hL.fderiv]
    exact hv v
  refine ⟨⟨synthesis_continuousOn hφ.continuousOn ha.continuousOn h0,fun x hx => ?_,?_⟩,he⟩
  · obtain ⟨L,hL,-⟩ := hd x hx
    exact hL.differentiableAt
  · refine continuousOn_clm_apply.mpr fun v => ?_
    have h2 := synthesis_continuousOn (a := fun x θ => spaceD (fun y => a y θ) x v)
      hφ.continuousOn (ha.direction hS v).continuousOn h0
    have h3 : ContinuousOn (fun z : (ℝ × Space) × Sphere =>
        ((spaceD (fun y => φ y z.2) z.1 v : ℝ) : ℂ) • a z.1 z.2) (closedSlab S ×ˢ univ) :=
      (hφ.direction hS v).ofReal.continuousOn.smul ha.continuousOn
    have h4 := synthesis_continuousOn (a := fun x θ =>
      ((spaceD (fun y => φ y θ) x v : ℝ) : ℂ) • a x θ) hφ.continuousOn h3 h1
    exact (h2.add (h4.const_smul Complex.I)).congr fun x hx => he x hx.1 v

end Synthesis

end Curvature.Aggregation.SpectralSum
