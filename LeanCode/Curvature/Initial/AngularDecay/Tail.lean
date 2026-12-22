import Curvature.Initial.AngularDecay.Basic
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# Comparing joint jets with a moving limit

Only the angle zero is needed for the quantitative estimate.
The constant at infinity moves with the angle, so its derivatives
record the two Euclidean terms in the normal variation.
-/

open Filter Metric Set
open scoped ContDiff Topology Matrix.Norms.Frobenius RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.AngularDecay
open Angular (Sphere)
open Parabolic.Graph (Field Ambient Label Plane Φ)
open Parabolic.Continuation.Weight (power power_pos)
open Continuity (times box)
open ForcedStrip (Phase Direction S2 Regular JointRegular AmbientTensor)
open Sobolev (axis)
open RicciCoordinates (Mat form field)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 1536
set_option backward.isDefEq.respectTransparency false

variable {F : Phase} {g k : Field} {w : Sphere} {d : Direction w}
variable {V E G : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G]

abbrev Space := ℝ × Label
def interior := Ioo (-2:ℝ) 2 ×ˢ (univ : Set Plane)
def atZero (z : Label) : Space := (0,z)

theorem interior_open : IsOpen interior := isOpen_Ioo.prod isOpen_univ
theorem interior_sub : interior ⊆ box 2 := prod_mono Ioo_subset_Icc_self Subset.rfl

def Tail (p : Label → Prop) : Prop :=
  ∃ R : ℝ, ∀ z ∈ interior, R < ‖z.2‖ → p z

variable {p q : Label → Prop}

theorem Tail.mono (h : Tail p) (e : ∀ w, p w → q w) : Tail q :=
  ⟨h.choose,fun w hw hr => e w (h.choose_spec w hw hr)⟩

theorem Tail.and (h : Tail p) (g : Tail q) : Tail (fun w => p w ∧ q w) :=
  ⟨max h.choose g.choose,fun w hw hr => ⟨h.choose_spec w hw ((le_max_left _ _).trans_lt hr),
    g.choose_spec w hw ((le_max_right _ _).trans_lt hr)⟩⟩

theorem Tail.all (h : ∀ z ∈ interior, p z) : Tail p := ⟨0,fun z hz _ => h z hz⟩

variable {f f' : Space → V} {a a' : ℝ → V} {u : Space → E} {b : ℝ → E} {n : ℕ}

structure Base (f : Space → V) (a : ℝ → V) : Prop where
  smooth : Tail (fun z => ContDiffAt ℝ 1 f (atZero z))
  ref : ContDiffAt ℝ ∞ a 0
  small : ∀ m : ℕ, ∃ C : ℝ, 0 ≤ C ∧ Tail
    (fun z => ‖f (atZero z) - a 0‖ ≤ C * power (-(m:ℝ)) z.2)

namespace Base

theorem congr (h : Base f a) (he : Tail (fun z => f' =ᶠ[𝓝 (atZero z)] f))
    (ha : a' =ᶠ[𝓝 0] a) : Base f' a' where
  smooth := (h.smooth.and he).mono fun _ e => e.1.congr_of_eventuallyEq e.2
  ref := h.ref.congr_of_eventuallyEq ha
  small m := by
    obtain ⟨C,hC,hc⟩ := h.small m
    exact ⟨C,hC,(hc.and he).mono fun _ e => by rw [e.2.eq_of_nhds,ha.eq_of_nhds]; exact e.1⟩

theorem pair (h : Base f a) (k : Base u b) :
    Base (fun p => (f p,u p)) (fun t => (a t,b t)) where
  smooth := (h.smooth.and k.smooth).mono fun _ e => e.1.prodMk e.2
  ref := h.ref.prodMk k.ref
  small m := by
    obtain ⟨C,hC,hc⟩ := h.small m
    obtain ⟨D,hD,hd⟩ := k.small m
    refine ⟨C+D,add_nonneg hC hD,(hc.and hd).mono fun z e => ?_⟩
    rw [add_mul,Prod.norm_def]
    exact max_le (e.1.trans (le_add_of_nonneg_right (mul_nonneg hD (power_pos _ _).le)))
      (e.2.trans (le_add_of_nonneg_left (mul_nonneg hC (power_pos _ _).le)))

theorem near (h : Base f a) {U : Set V} (hu : U ∈ 𝓝 (a 0)) :
    Tail (fun z => f (atZero z) ∈ U) := by
  obtain ⟨ε,hε,he⟩ := Metric.mem_nhds_iff.mp hu
  obtain ⟨C,hC,R,hR⟩ := h.small 1
  refine ⟨max R (C/ε),fun w hw ht => he (mem_ball.mpr ?_)⟩
  have hh := hR w hw ((le_max_left _ _).trans_lt ht)
  rw [dist_eq_norm]
  refine hh.trans_lt ?_
  rw [power,Nat.cast_one,Real.rpow_neg (Parabolic.Continuation.Weight.pos _).le,
    Real.rpow_one,← div_eq_mul_inv,div_lt_iff₀ (Parabolic.Continuation.Weight.pos _)]
  rw [mul_comm]
  exact (div_lt_iff₀ hε).mp (((le_max_right _ _).trans_lt ht).trans_le
    (Parabolic.Continuation.Weight.norm_le _))

theorem map (h : Base f a) {φ : V → E} (hφ : ContDiffAt ℝ ∞ φ (a 0)) :
    Base (φ ∘ f) (φ ∘ a) where
  smooth := (h.smooth.and (h.near ((hφ.of_le (by simp : (1:ℕ∞ω) ≤ ∞)).eventually (by simp)))).mono
    fun z e => ContDiffAt.comp _ e.2 e.1
  ref := hφ.comp 0 h.ref
  small m := by
    obtain ⟨K,U,hU,hk⟩ := (hφ.of_le (by simp : (1:ℕ∞ω) ≤ ∞)).exists_lipschitzOnWith
    obtain ⟨C,hC,hc⟩ := h.small m
    refine ⟨K*C,by positivity,((h.near hU).and hc).mono fun z e => ?_⟩
    have hh := hk.dist_le_mul (f (atZero z)) e.1 (a 0) (mem_of_mem_nhds hU)
    rw [dist_eq_norm,dist_eq_norm] at hh
    rw [mul_assoc]
    exact hh.trans (mul_le_mul_of_nonneg_left e.2 K.coe_nonneg)

end Base
end Curvature.Initial.AngularDecay
