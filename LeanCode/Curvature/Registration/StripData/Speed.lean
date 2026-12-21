import Curvature.Registration.StripData.Differential
import Curvature.Registration.FamilyParameters

/-!
# Causal speed in the signed normal product

For `st:fd188-1:strip-data` and `st:fd188-1:strip`, the clock rate is
the first coordinate of the normal frame and the physical spatial norm
is bounded below by the signed comparison in the Cartesian labels.
-/

open Filter MeasureTheory Module Set Metric Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Real
noncomputable section

namespace Curvature.Registration
open Harmonic (X)
open Temporal (Leaf Model)
open Scalar (Target)
open Einstein (spacetime point spacePart)
local notation "A" => 𝓡∂ 4
local notation "S" => 𝓘(ℝ,X)
local notation "D₄" => 𝓘(ℝ,Target)
local notation "D" => 𝓘(ℝ,Model)

namespace UnitSlab
variable (R : UnitSlab true)

theorem frame_split (s : R.J) (x v : X) (a : ℝ) :
    R.frame s.val x (a,v) =
      (a * R.n (R.Y (s.val,x))) • R.T (R.Y (s.val,x)) + R.frame s.val x (0,v) := by
  rw [frame,Scalar.frame_apply,Scalar.frame_space,normalVelocity,smul_smul]

theorem frame_normal (s : R.J) (x v : X) :
    R.g (R.Y (s.val,x)) (R.T (R.Y (s.val,x))) (R.frame s.val x (0,v)) = 0 := by
  rw [R.frame_spatial]
  exact (R.slab.spacelike s).normal (R.label s x) _

theorem frame_spatial_norm (s : R.J) (x v : X) :
    R.g (R.Y (s.val,x)) (R.frame s.val x (0,v)) (R.frame s.val x (0,v)) =
      inducedField S S (R.label s) (R.γ s) x v v := by
  rw [R.frame_spatial]
  rfl

theorem frame_time_read (s : R.J) (x v : X) (a : ℝ) :
    mvfderiv A R.τ (R.Y (s.val,x)) (R.frame s.val x (a,v)) = a := by
  let L : Target →L[ℝ] ℝ := EuclideanSpace.proj 0
  have he : L ∘ R.coordinates.toFun = R.τ := funext R.coordinate_time
  rw [← he,projection_deriv (R.coordinate_forward.mdifferentiable (by simp) _),R.frame_read]
  exact Einstein.point_time a v

theorem frame_space_read (s : R.J) (x v : X) (a : ℝ) :
    mvfderiv A R.P (R.Y (s.val,x)) (R.frame s.val x (a,v)) = v := by
  have he : spaceProjection ∘ R.coordinates.toFun = R.P :=
    funext fun _ => Einstein.spacePart_point _ _
  rw [← he,projection_deriv (R.coordinate_forward.mdifferentiable (by simp) _),R.frame_read]
  exact Einstein.spacePart_point _ _

theorem causal_speed (p : FamilyParameters) (hc : R.Comparable p.M)
    (q : R.M) (V : TangentSpace A q) (hv : V = 0 ∨ Causal.Future A R.g R.T q V) :
    ‖mvfderiv A R.P q V‖ ≤ p.C₀ * mvfderiv A R.τ q V := by
  rcases hv with rfl|hv
  · simp
  obtain ⟨⟨s,x⟩,rfl⟩ := R.product.onto q
  obtain ⟨⟨a,v⟩,rfl⟩ := (R.frame_invertible s x).surjective V
  change ‖mvfderiv A R.P (R.Y (s.val,x)) (R.frame s.val x (a,v))‖ ≤
    p.C₀ * mvfderiv A R.τ (R.Y (s.val,x)) (R.frame s.val x (a,v))
  rw [R.frame_space_read,R.frame_time_read]
  let q := R.Y (s.val,x)
  let w := R.frame s.val x (0,v)
  have hu : R.g q (R.T q) (R.T q) = -1 := normal_unit (R.slab.timelike q)
  have ho : R.g q (R.T q) w = 0 := R.frame_normal s x v
  have he : R.g q w (R.T q) = 0 := (R.slab.metric.symm q _ _).trans ho
  have hd : R.g q (R.T q) (R.frame s.val x (a,v)) < 0 := hv.directed
  rw [R.frame_split,map_add,map_smul,hu,ho,smul_eq_mul,mul_neg_one,add_zero,neg_lt_zero] at hd
  have hn : 0 < R.n q := lapse_pos (R.slab.timelike q)
  have ha : 0 < a := pos_of_mul_pos_left hd hn.le
  have h : R.g q (R.frame s.val x (a,v)) (R.frame s.val x (a,v)) ≤ 0 := hv.causal
  rw [R.frame_split] at h
  change R.g q ((a * R.n q) • R.T q + w) ((a * R.n q) • R.T q + w) ≤ 0 at h
  rw [map_add (R.g q),add_apply,map_smul (R.g q),
    smul_apply,map_add,map_smul,hu,ho,map_add,map_smul,he,
    smul_eq_mul,smul_eq_mul,smul_eq_mul] at h
  have hl : p.M⁻¹ * ‖v‖^2 ≤ R.g q w w := (hc s x v).1.trans_eq (R.frame_spatial_norm s x v).symm
  have hle : a * R.n q ≤ a := mul_le_of_le_one_right ha.le (R.cartan.lapse_le q)
  have h' : p.M⁻¹ * ‖v‖^2 ≤ a^2 := by
    refine hl.trans (le_trans ?_ (pow_le_pow_left₀ hd.le hle 2))
    nlinarith only [h]
  have hm : 0 < p.M := zero_lt_one.trans_le p.one_le
  rw [inv_mul_le_iff₀ hm] at h'
  apply le_of_sq_le_sq _ (mul_pos p.C₀_pos ha).le
  rw [FamilyParameters.C₀,mul_pow,mul_pow,Real.sq_sqrt p.A_pos.le,FamilyParameters.A]
  nlinarith only [h',mul_nonneg hm.le (sq_nonneg a)]

end UnitSlab

namespace SignedWitness
variable {p : FamilyParameters} {η d : ℝ} (B : SignedWitness true p.M η)
    (hd : 0 < d) (hη : 0 < η)

theorem cap_contains : (p.terminal hd hη).Q ⊆ B.R.coordinates.target := by
  intro z hz
  have h : z 0 ∈ Icc (-(1/2)) 0 := by
    have H := hz.1
    rw [CapParameters.half,show (p.terminal hd hη).σ = -1 from rfl,
      uIcc_of_ge (by norm_num),neg_div] at H
    exact H
  exact ⟨by linarith [h.1],h.2⟩

def reference : CapReference (p.terminal hd hη) A B.R.g B.R.J B.R.τ where
  dimension := B.R.C.dim
  atlas := B.R.C.atlas
  metric := B.R.C.metric
  orientation := B.R.C.orientation
  vacuum := B.R.slab.vacuum
  clock := B.R.C.clock
  interval := by
    rw [CapParameters.unit,show (p.terminal hd hη).σ = -1 from rfl,uIcc_of_ge (by norm_num)]
    rfl
  onto := B.R.slab.onto
  timelike := B.R.C.timelike
  past := B.R.C.past
  boundary := fun q h => (B.R.cartan.boundary_iff q).mpr (.inr h)
  leaf := fun s => (B.R.slab.level s).smooth
  spatial := fun s => (B.R.slab.level s).spatial
  maximal := fun s => (B.R.slab.level s).maximal
  lapse_bounds := fun q => ⟨B.bounds.lapse q,B.R.cartan.lapse_le q⟩
  y := B.R.coordinates
  source_open := isOpen_lt continuous_const B.R.slab.clock_smooth.continuous
  target_relative := by
    rw [(p.terminal hd hη).side_terminal rfl]
    exact ⟨{z | -1 < z 0},isOpen_lt continuous_const (EuclideanSpace.proj 0).continuous,rfl⟩
  smooth := B.R.coordinate_forward.contMDiffOn
  inverse_smooth := B.R.coordinate_smooth
  forward := fun q _ a ha => B.R.forward_germ q a ha
  inverse := fun _ hz => B.R.inverse_germ hz
  time := fun q _ => B.R.coordinate_time q
  germs := fun _ hz _ => B.R.cap_germ hz
  contains := B.cap_contains hd hη
  compare := by
    intro z hz v
    have h := B.cap_contains hd hη hz
    rw [B.R.cap_spatial h]
    let s : B.R.J := ⟨z 0,⟨h.1.le,h.2⟩⟩
    have hm : p.M ≤ p.A := by unfold FamilyParameters.A; linarith [p.one_le]
    have hm' : 0 < p.M := zero_lt_one.trans_le p.one_le
    obtain ⟨hl,hu⟩ := B.comparable rfl s (spacePart z) v
    have hi : p.A⁻¹ ≤ p.M⁻¹ := by simpa only [one_div] using one_div_le_one_div_of_le hm' hm
    exact ⟨(mul_le_mul_of_nonneg_right hi (sq_nonneg _)).trans hl,
      hu.trans (mul_le_mul_of_nonneg_right hm (sq_nonneg _))⟩
  time_column := fun _ hz => B.R.cap_velocity (B.cap_contains hd hη hz)
  speed := by
    have he : spacePart ∘ B.R.coordinates.toFun = B.R.P :=
      funext fun _ => Einstein.spacePart_point _ _
    rw [he]
    exact fun q _ _ v hv => B.R.causal_speed p (B.comparable rfl) q v (Or.inr hv)

end SignedWitness
end Curvature.Registration
