import Curvature.Aggregation.AngularSlots.Lift
import Curvature.Aggregation.PhaseTransport.Slots
import Curvature.TransportCap.Fields

/-!
# Component arrays of the slot fields

The arrays of Definition `st:fd144-1:slots` in a Borel orthonormal frame which does not depend on
the angle. The coefficients `τ, χ, d, ζ, α, k` and the outside factor `𝔞 = ∇ log n` are jointly
smooth, so that their components are jointly Borel on the slab times the sphere. Their Euclidean
lengths are the metric lengths. The components of a covector are those of the raised vector.
-/

open Filter Set MeasureTheory Metric Module
open scoped ContDiff Manifold Topology ENNReal
noncomputable section

namespace Curvature.Aggregation.CapInputs

open Angular (Space Sphere σ)
open Dispersive.Rays (scalar joint_eval joint_const joint_scalar joint_diff joint_N joint_gradP
  joint_chi joint_zeta)
open IsManifold (maximalAtlas)
open Optical Optical.AngularGeometry Optical.AngularGeometry.NormalSlab
open Optical.NormalData (Event)
open TransportCap (SliceFrame joint_borel)

/-- The arrays in `(ℂ³)^{⊗a}`, with the scalars for `a = 0`. -/
abbrev Slots (a : ℕ) : Type := EuclideanSpace ℂ (Fin a → Fin 3)

variable {S Kg : ℝ}

/-! ### Jointly Borel functions -/

/-- The functions on the slab times all angles which are jointly Borel there. -/
def JointBorel {W : Type*} [MeasurableSpace W] (S : ℝ) (Y : Event → Sphere → W) : Prop :=
  Measurable (((Icc 0 S ×ˢ univ) ×ˢ univ).restrict (Function.uncurry Y))

namespace JointBorel

variable {W : Type*} [MeasurableSpace W] {Y Y' : Event → Sphere → W}

theorem congr (hY : JointBorel S Y) (h : ∀ q : Event, q.1 ∈ Icc 0 S → ∀ θ, Y' q θ = Y q θ) :
    JointBorel S Y' := by
  have h₁ : ((Icc 0 S ×ˢ (univ : Set Space)) ×ˢ (univ : Set Sphere)).restrict
      (Function.uncurry Y') = ((Icc 0 S ×ˢ univ) ×ˢ univ).restrict (Function.uncurry Y) :=
    funext fun z => h z.val.1 z.property.1.1 z.val.2
  exact (congrArg Measurable h₁).mpr hY

/-- A jointly Borel function is Borel on the slab at every angle. -/
theorem at_angle (hY : JointBorel S Y) (θ : Sphere) :
    Measurable ((Icc 0 S ×ˢ univ).restrict fun q => Y q θ) :=
  hY.comp (f := fun q : ↥(Icc 0 S ×ˢ (univ : Set Space)) =>
    (⟨(q.val,θ),q.property,mem_univ _⟩ : ↥((Icc 0 S ×ˢ (univ : Set Space)) ×ˢ (univ : Set Sphere))))
    (measurable_subtype_coe.prodMk measurable_const).subtype_mk

/-- A function which is Borel on the slab is jointly Borel. -/
theorem of_slab {Z : Event → W} (hZ : Measurable ((Icc 0 S ×ˢ univ).restrict Z)) :
    JointBorel S fun q _ => Z q :=
  hZ.comp (f := fun z : ↥((Icc 0 S ×ˢ (univ : Set Space)) ×ˢ (univ : Set Sphere)) =>
    (⟨z.val.1,z.property.1⟩ : ↥(Icc 0 S ×ˢ (univ : Set Space))))
    (measurable_fst.comp measurable_subtype_coe).subtype_mk

theorem comp₂ {W' Z : Type*} [MeasurableSpace W'] [MeasurableSpace Z] {X : Event → Sphere → W'}
    (hY : JointBorel S Y) (hX : JointBorel S X) {Φ : W → W' → Z}
    (hΦ : Measurable (Function.uncurry Φ)) : JointBorel S fun q θ => Φ (Y q θ) (X q θ) :=
  hΦ.comp (hY.prodMk hX)

/-- Arrays with jointly Borel real components are jointly Borel. -/
theorem array {r : ℕ} {f : (Fin r → Fin 3) → Event → Sphere → ℝ} (h : ∀ I, JointBorel S (f I)) :
    JointBorel S fun q θ => (WithLp.toLp 2 fun I => (f I q θ : ℂ) : Slots r) :=
  (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.mpr fun I =>
    Complex.measurable_ofReal.comp (h I))

end JointBorel

/-! ### Components in a Borel frame -/

namespace ChartedSlab

variable (G : ChartedSlab S Kg) (e : SliceFrame G.slab)

/-- The vectors of a Borel frame are Borel functions on the slab. -/
theorem frame_borel (i : Fin 3) :
    Measurable ((Icc 0 S ×ˢ univ).restrict fun q : Event => e.basis q i) := by
  have h₀ : OpenPartialHomeomorph.refl Space ∈ maximalAtlas 𝓘(ℝ,Space) ∞ Space := by
    rw [← chartAt_self_eq (x := (0:Space))]
    exact IsManifold.chart_mem_maximalAtlas _
  refine Eq.mp (congrArg Measurable (funext fun z => ?_)) (e.borel i _ h₀)
  have h₂ : (mfderiv 𝓘(ℝ,Space) 𝓘(ℝ,Space) (OpenPartialHomeomorph.refl Space) z.val.2 :
      Space →L[ℝ] Space) = ContinuousLinearMap.id ℝ Space := mfderiv_id
  exact congrArg (fun L : Space →L[ℝ] Space => L (e.basis z.val i)) h₂

/-- The spatial components of a covariant tensor in a Borel frame are jointly Borel if this holds
for its values on constant vectors. -/
theorem components_borel {r : ℕ} {T : Event → Sphere → Event [×r]→L[ℝ] ℝ}
    (hT : ∀ v : Fin r → Space, JointBorel S fun q θ => T q θ fun i => ((0:ℝ),v i)) :
    JointBorel S fun q θ => (WithLp.toLp 2 fun I =>
      ((T q θ fun i => ((0:ℝ),e.basis q (I i)) : ℝ) : ℂ) : Slots r) := by
  let E (l : Fin 3) : Space := EuclideanSpace.single l 1
  have h₂ (q : Event) (θ : Sphere) (I : Fin r → Fin 3) :
      (T q θ fun i => ((0:ℝ),e.basis q (I i))) = ∑ L : Fin r → Fin 3,
        (∏ i, (e.basis q (I i)) (L i)) * T q θ fun i => ((0:ℝ),E (L i)) := by
    have h₃ (v : Space) : ((0:ℝ),v) = ∑ l, v l • ((0:ℝ),E l) := by
      have h₄ := (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr v
      refine Prod.ext ?_ ?_
      · simp [Prod.fst_sum]
      · rw [Prod.snd_sum]
        refine h₄.symm.trans (Finset.sum_congr rfl fun l _ => ?_)
        rw [EuclideanSpace.basisFun_apply]
        rfl
    calc (T q θ fun i => ((0:ℝ),e.basis q (I i))) =
        T q θ fun i => ∑ l, (e.basis q (I i)) l • ((0:ℝ),E l) :=
          congrArg (T q θ) (funext fun i => h₃ _)
      _ = ∑ L : Fin r → Fin 3, T q θ fun i => (e.basis q (I i)) (L i) • ((0:ℝ),E (L i)) :=
          (T q θ).toMultilinearMap.map_sum fun i l => (e.basis q (I i)) l • ((0:ℝ),E l)
      _ = _ := Finset.sum_congr rfl fun L _ =>
          (T q θ).toMultilinearMap.map_smul_univ (fun i => (e.basis q (I i)) (L i)) _
  refine JointBorel.array fun I => JointBorel.congr (Y := fun q θ => ∑ L : Fin r → Fin 3,
    (∏ i, (e.basis q (I i)) (L i)) * T q θ fun i => ((0:ℝ),E (L i))) ?_ fun q _ θ => h₂ q θ I
  refine Finset.measurable_fun_sum _ fun L _ => ?_
  refine (Finset.measurable_fun_prod _ fun i _ => ?_).mul (hT fun i => E (L i))
  exact JointBorel.of_slab (Z := fun q => (e.basis q (I i)) (L i))
    ((EuclideanSpace.proj (𝕜 := ℝ) (L i)).continuous.measurable.comp (G.frame_borel e (I i)))

theorem tensor_borel {r : ℕ} {T : Event → Sphere → Event [×r]→L[ℝ] ℝ}
    (hT : G.phase.JointTensor T) :
    JointBorel S fun q θ => (WithLp.toLp 2 fun I =>
      ((T q θ fun i => ((0:ℝ),e.basis q (I i)) : ℝ) : ℂ) : Slots r) :=
  G.components_borel e fun v => joint_borel (joint_eval hT fun i => joint_const (v i))

variable {G}

/-- The components of a covector of the slice. -/
def covArray (q : Event) (a : Space →L[ℝ] ℝ) : Slots 1 :=
  WithLp.toLp 2 fun I => (a (e.basis q (I 0)) : ℂ)

section Slab

variable {q : Event} (hq : q.1 ∈ Icc 0 S)
include hq

/-- The components of a covector in an orthonormal frame are those of the raised vector. -/
theorem covArray_raise (a : Space →L[ℝ] ℝ) :
    covArray e q a = WithLp.toLp 2 fun I =>
      (G.slab.slice q (Canonical.raise G.slab q a) (e.basis q (I 0)) : ℂ) := by
  ext I
  exact congrArg Complex.ofReal (Canonical.raise_pair (D := G.slab) hq a _).symm

/-- `α^♭ = k₁ - ζ` for the arrays in one frame. -/
theorem array_alpha (θ : Sphere) : G.array e .alpha q θ =
    covArray e q (Canonical.k₁ G.phase q θ) - covArray e q (Canonical.zeta G.phase q θ) := by
  ext I
  have h : G.slab.slice q (Canonical.alpha G.phase q θ) (e.basis q (I (0 : Fin 1))) =
      Canonical.k₁ G.phase q θ (e.basis q (I (0 : Fin 1))) -
        Canonical.zeta G.phase q θ (e.basis q (I (0 : Fin 1))) :=
    Canonical.alpha_pair G.phase θ hq _
  exact (congrArg Complex.ofReal h).trans (Complex.ofReal_sub _ _)

end Slab

/-! ### The coefficients -/

variable (G)

theorem joint_second (v w : Space) : G.phase.JointFunction fun q θ =>
    (G.phase.jet q θ).k ((0:ℝ),v) ((0:ℝ),w) :=
  .of fun ψ hψ => ⟨fun χ hχ q => ((G.phase.optics hχ hψ).jet q).k
    (PositivePhase.vectorIn χ ψ (fun _ _ => ((0:ℝ),v)) q)
    (PositivePhase.vectorIn χ ψ (fun _ _ => ((0:ℝ),w)) q),fun θ hθ =>
    ⟨fun χ hχ => LocalOptics.smooth_k.apply₂ (joint_const v χ hχ ψ hψ) (joint_const w χ hχ ψ hψ),
      fun χ hχ p hp hx => by
        rw [(G.phase.jet_chart hχ hψ hp hx hθ).k,
          ((joint_const (P := G.phase) v).comp hψ hθ).value χ hχ p hp hx,
          ((joint_const (P := G.phase) w).comp hψ hθ).value χ hχ p hp hx]⟩⟩

/-- The component arrays of the coefficients are jointly Borel. -/
theorem array_borel (C : CapField) : JointBorel S (G.array e C) := by
  have hk : JointBorel S fun q θ => covArray e q (Canonical.k₁ G.phase q θ) := by
    refine (G.tensor_borel e (T := fun q θ => one (G.phase.jet q θ).kappa)
      (.of fun _ hψ => ⟨_,fun _ hθ => PositivePhase.comp_kappa hψ hθ⟩)).congr fun q hq θ => ?_
    ext I
    refine congrArg Complex.ofReal ?_
    change _ = (G.phase.jet q θ).k (G.phase.N q θ) (G.phase.proj q θ (0,e.basis q (I 0)))
    rw [PhaseSlab.proj_slice]
    rfl
  have hz : JointBorel S fun q θ => covArray e q (Canonical.zeta G.phase q θ) :=
    G.tensor_borel e joint_zeta
  cases C with
  | tau => exact G.tensor_borel e (joint_scalar (TransportCap.joint_tau G.phase))
  | chi => exact G.tensor_borel e joint_chi
  | d => exact G.tensor_borel e (joint_scalar (TransportCap.joint_d G.phase))
  | zeta => exact hz
  | alpha =>
    exact (hk.comp₂ hz (Φ := fun x y => x - y) measurable_sub).congr fun q hq θ =>
      array_alpha e hq θ
  | k =>
    exact G.components_borel e (T := fun q θ => two (G.phase.jet q θ).k) fun v =>
      joint_borel (G.joint_second (v 0) (v 1))
  | k₁ => exact hk

/-- The array of the outside factor `𝔞 = ∇ log n`. -/
def lapseArray (q : Event) : Slots 1 :=
  covArray e q (G.slab.slice q (Canonical.logGrad G.slab q))

theorem lapseArray_norm {q : Event} (hq : q.1 ∈ Icc 0 S) : ‖G.lapseArray e q‖ = G.lapseSlope q := by
  refine Eq.trans ?_ (Canonical.len_lower (D := G.slab) hq _)
  rw [Canonical.len_frame (D := G.slab) hq (e.ortho q hq),EuclideanSpace.norm_eq]
  refine congrArg Real.sqrt (Finset.sum_congr rfl fun I _ => ?_)
  exact congrArg (· ^ 2) (Complex.norm_real _)

theorem lapseArray_borel : Measurable ((Icc 0 S ×ˢ univ).restrict (G.lapseArray e)) := by
  have h₁ : G.phase.JointFunction fun q _ => Real.log (G.slab.n q) := fun χ hχ ψ hψ =>
    (PhaseTransport.joint_lapse (P := G.phase) χ hχ ψ hψ).log fun z hz => by
      obtain ⟨p,θ,hp,hx,hθ,rfl⟩ := G.phase.of_chart hz
      exact (G.slab.positive p.1 hp _).ne'
  have h₂ : JointBorel S fun q _ => G.lapseArray e q := by
    refine (G.components_borel e (T := fun q _ => one
      (diff (Time.Domain.closedInterval G.pos) (fun q => Real.log (G.slab.n q)) q)) fun v =>
        joint_borel (joint_diff h₁ (joint_const (v 0)))).congr fun q hq θ => ?_
    ext I
    exact congrArg Complex.ofReal (Canonical.logGrad_pair (D := G.slab) hq (e.basis q (I 0)))
  exact h₂.at_angle ⟨EuclideanSpace.single 0 1,by simp⟩

end ChartedSlab

end Curvature.Aggregation.CapInputs
