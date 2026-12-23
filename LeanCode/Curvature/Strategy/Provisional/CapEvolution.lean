import Curvature.Optical.Buffer.AntipodalPhase
import Curvature.Optical.InitialCap.Slab.CapInput
import Curvature.Optical.MassiveShear.Closed
import Curvature.ReferenceLapse.NormalEquation
import Curvature.Strategy.Provisional.CapSection
import Curvature.Strategy.Provisional.Exterior
import Curvature.Strategy.Provisional.JetFields

/-!
# The signed phases as evolutions of the physical cap

For Lemma `st:fd152-2:cap-traces`. The increasing phase `-v_σ` at the angle `-σω` of the seed solves
the eikonal equation of the normal product, is smooth in all variables and starts from the seed of
the cap input. With the maximal lapse equation at time zero it is an evolution of the cap input, and
its physical fields at time zero are the fields of the signed phase at the angle ω.
-/

open Filter MeasureTheory Metric Set Matrix Manifold
open scoped Curvature.Optical.Slab ContDiff Topology Manifold RealInnerProductSpace
open scoped Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Strategy.Provisional

open Angular (Space Sphere planeAt)
open Dispersive.Rays (TransportedDatum mu Bb)
open Initial
open Initial.Annulus (CutoffInput Parameters)
open Initial.SignedChart (argument)
open Optical
open Optical.AngularGeometry (NormalSlab)
open Optical.BoundaryOptics (Input JetInput slab)
open Optical.Buffer (coefMatrix)
open Optical.InitialCap (Arrays Evolution VacuumPhase chart_metric pull)
open Optical.NormalData (Family Model Sign plus minus signs)
open Optical.NormalizedPhase (SmoothAngles)
open RicciCoordinates (Mat field form)

set_option synthInstance.maxSize 3072

variable {S : ℝ}

/-! ### The angle of the seed -/

/-- The angle `-σω` of the seed for the signed phase at the angle ω. -/
def seedArgument (σ : Sign) (θ : Sphere) : Sphere := -argument σ θ

@[simp] theorem seedArgument_plus (θ : Sphere) : seedArgument plus θ = -θ := by
  rw [seedArgument,SignedChart.argument_plus]

@[simp] theorem seedArgument_minus (θ : Sphere) : seedArgument minus θ = θ := by
  rw [seedArgument,SignedChart.argument_minus,neg_neg]

theorem seedArgument_twice (σ : Sign) (θ : Sphere) : seedArgument σ (seedArgument σ θ) = θ := by
  rcases signs σ with rfl | rfl <;> simp

theorem seedArgument_val (σ : Sign) (θ : Sphere) :
    (seedArgument σ θ).val = -(σ.val • θ.val) := by
  rcases signs σ with rfl | rfl
  · rw [seedArgument_plus,coe_neg_sphere]
    exact congrArg Neg.neg (one_smul ℝ θ.val).symm
  · rw [seedArgument_minus]
    exact ((congrArg Neg.neg (neg_one_smul ℝ θ.val)).trans (neg_neg _)).symm

/-! ### The increasing phase in the angle of the seed -/

variable (T : TransportedDatum S) (σ : Sign)

/-- The signed optical datum of `v_σ` at one angle. -/
def capDatum (θ : Sphere) : ClosedData 0 S Space Space :=
  (T.phase σ).closed (mem_univ θ) T.pos rfl T.vacuum T.maximal

/-- The increasing phase `-v_σ` as a function of the angle of the seed. -/
def seedPhase : Family := fun q => (T.phase σ).u (q.1,q.2.1,seedArgument σ q.2.2)

theorem seedPhase_smooth : Slab.SmoothParam Model (Icc 0 S) (seedPhase T σ) := by
  have h₀ := NormalData.param_iff_angles.mp (T.smooth σ)
  have h₁ : SmoothAngles (Icc 0 S) univ
      fun z : ℝ × Space × Sphere => T.u σ (z.1,z.2.1,seedArgument σ z.2.2) := by
    rcases signs σ with rfl | rfl
    · simpa only [seedArgument_plus] using h₀.antipode
    · simpa only [seedArgument_minus] using h₀
  exact NormalData.param_iff_angles.mpr (h₁.map (a := fun r : ℝ => -(σ.val * r))
    (contDiff_const.mul contDiff_id).neg)

/-- The normal product with the increasing phase `-v_σ` in the angle of the seed. -/
def seedVacuum : VacuumPhase S where
  pos := T.pos
  a := T.slab.onTimes (NormalSlab.times_eq rfl)
  vacuum := by
    obtain ⟨θ⟩ : Nonempty Sphere := (NormedSpace.sphere_nonempty.mpr zero_le_one).to_subtype
    exact (capDatum T σ θ).interior.vacuum
  positive z hz := T.slab.positive z.1 hz.1 z.2
  metric t ht := T.slab.riemannian t ht
  smooth_n := slab_lapse_smooth T
  smooth_h := slab_slice_smooth T
  u := seedPhase T σ
  smooth_u := seedPhase_smooth T σ
  eikonal z hz w := by
    have hu : ((capDatum T σ (seedArgument σ w)).capInput fun _ _ => mem_univ _).u =
        fun q => seedPhase T σ (q.1,q.2,w) := funext fun _ => neg_neg _
    have h := ((capDatum T σ (seedArgument σ w)).capInput fun _ _ => mem_univ _).eikonal z hz
    rw [hu] at h
    exact h

/-- At the angle `-σω` the input has the values of the signed phase at the angle ω. -/
theorem seedVacuum_jet (θ : Sphere) :
    JetInput (T.phase σ) θ ((seedVacuum T σ).input (seedArgument σ θ)) where
  times := rfl
  lapse _ _ := rfl
  metric _ _ := rfl
  phase z _ := by
    change (T.phase σ).u (z.1,z.2,seedArgument σ (seedArgument σ θ)) = _
    rw [seedArgument_twice]
    rfl

/-! ### The fields at time zero -/

/-- The arrays in the angle of the signed phase. -/
def turnedArrays (R : Arrays) (σ : Sign) : Arrays where
  g := R.g
  k := R.k
  n := R.n
  b θ := R.b (seedArgument σ θ)
  N θ := R.N (seedArgument σ θ)
  proj θ := R.proj (seedArgument σ θ)
  chi θ := R.chi (seedArgument σ θ)
  kP θ := R.kP (seedArgument σ θ)
  tau θ := R.tau (seedArgument σ θ)
  kappa θ := R.kappa (seedArgument σ θ)
  kappaBar θ := R.kappaBar (seedArgument σ θ)
  zeta θ := R.zeta (seedArgument σ θ)
  dlogb θ := R.dlogb (seedArgument σ θ)
  d θ := R.d (seedArgument σ θ)
  nu θ := R.nu (seedArgument σ θ)
  M θ := R.M (seedArgument σ θ)
  H θ := R.H (seedArgument σ θ)

/-- The fields of the signed phase at time zero are the physical fields of the evolution at the
angle of the seed. -/
theorem capArrays_turned : capArrays T σ =
    turnedArrays ((seedVacuum T σ).arrays (capArrays T σ).g (capArrays T σ).k) σ := by
  have hz (x : Space) : ((0,x) : ℝ × Space) ∈ slab S := ClosedData.mem (zero_time T)
  have hp (x : Space) : ((0,x) : ℝ × Space).1 ∈ Icc 0 S := zero_time T
  have H := seedVacuum_jet T σ
  refine Arrays.ext rfl rfl rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    refine funext fun θ => funext fun x => ?_
  · exact (T.phase_b (hp x)).symm.trans ((H θ).b (hz x))
  · exact congrArg Prod.snd ((T.phase_N (hp x)).symm.trans ((H θ).N (hz x)))
  · exact ContinuousLinearMap.ext fun v => congrArg Prod.snd
      ((T.phase_proj (hp x) ((0:ℝ),v)).symm.trans ((H θ).proj (hz x) ((0:ℝ),v)))
  · exact ContinuousLinearMap.ext fun v => ContinuousLinearMap.ext fun w =>
      (H θ).chi (hz x) ((0:ℝ),v) ((0:ℝ),w)
  · exact ContinuousLinearMap.ext fun v => ContinuousLinearMap.ext fun w =>
      jet_eta (H θ) (hz x) ((0:ℝ),v) ((0:ℝ),w)
  · exact jet_trace (H θ) (hz x) (mem_univ θ)
  · exact ContinuousLinearMap.ext fun v => (H θ).kappa (hz x) ((0:ℝ),v)
  · exact ContinuousLinearMap.ext fun v => jet_kappaBar (H θ) (hz x) ((0:ℝ),v)
  · exact ContinuousLinearMap.ext fun v => (H θ).zeta (hz x) ((0:ℝ),v)
  · exact ContinuousLinearMap.ext fun v => jet_logb (H θ) (hz x) ((0:ℝ),v)
  · exact (jet_defects (H θ) (hz x)).1
  · exact (jet_defects (H θ) (hz x)).2
  · exact jet_mass (H θ) (hz x) (mem_univ θ)
  · exact jet_incoming (H θ) (hz x)

/-! ### The evolution of a cap input -/

variable {T}

/-- The lapse equation passes to an equal metric with an equal second form. -/
private theorem lapse_transfer {g g' k k' : BilinearField 𝓘(ℝ,Space) Space}
    (hg : IsRiemannian 𝓘(ℝ,Space) g) (hg' : IsRiemannian 𝓘(ℝ,Space) g') (h : g = g')
    (hk : k = k') {f : Space → ℝ} {x : Space}
    (he : Harmonic.laplacian hg f x = f x * Initial.normSq hg k x) :
    Harmonic.laplacian hg' f x = f x * Initial.normSq hg' k' x := by
  subst h hk
  exact he

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}
    {P : Preparation p} {D : CutoffInput p} {hs : D.d.η.toReal ≤ P.threshold}

/-- The arrays of the initial metric and second form are those of the cap input. -/
theorem CapValues.matrices (h : CapValues P D hs T) :
    (capArrays T σ).g = D.h ∧ (capArrays T σ).k = D.l := by
  have hc (B : Mat 3) (F : Chart.Form Space) (hF : F = form B) : coefMatrix F = B := by
    subst hF
    exact Matrix.ext fun i j => RicciCoordinates.form_axis B i j
  exact ⟨funext fun x => hc _ _ (h.metric x),funext fun x => hc _ _
    (ContinuousLinearMap.ext fun u => ContinuousLinearMap.ext fun v => h.second x u v)⟩

/-- The signed phase in the angle of the seed is an evolution of the cap input, when its initial
lapse tends to one. -/
def capEvolution (h : CapValues P D hs T)
    (hl : Tendsto (fun x => T.slab.n (0,x)) (cocompact Space) (𝓝 1)) :
    Evolution D (P.U D hs) S where
  toVacuumPhase := seedVacuum T σ
  initial := h.metric
  second w x := (Input.k_slab _ T.slab rfl (fun _ _ => rfl) (fun _ _ => rfl)
    (ClosedData.mem (zero_time T))).trans
      (ContinuousLinearMap.ext fun u => ContinuousLinearMap.ext fun v => h.second x u v)
  decay := hl
  equation x := lapse_transfer (T.slab.riemannian 0 (zero_time T)) (chart_metric D).riemannian
    (funext h.metric) (funext fun y => ContinuousLinearMap.ext fun u =>
      ContinuousLinearMap.ext fun v => h.second y u v)
    (ReferenceLapse.NormalEquation.lapse_equation (D := T.slab) (zero_time T) x T.vacuum T.maximal)
  seed x w := by
    change -T.v σ (0,x) (seedArgument σ w) = _
    rw [h.v,neg_neg]
    exact congrArg (fun q => P.U D hs (x,q)) (seedArgument_twice σ w)

theorem capEvolution_fields (h : CapValues P D hs T)
    (hl : Tendsto (fun x => T.slab.n (0,x)) (cocompact Space) (𝓝 1)) :
    capArrays T σ = turnedArrays (capEvolution σ h hl).fields σ := by
  obtain ⟨h₁,h₂⟩ := h.matrices σ
  rw [capArrays_turned,h₁,h₂]
  rfl

end Curvature.Strategy.Provisional
