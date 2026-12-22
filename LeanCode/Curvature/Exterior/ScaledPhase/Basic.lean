import Curvature.Exterior.PhaseInverse.Bounds
import Curvature.Exterior.Star
import Curvature.Optical.NormalData.Phase

/-!
# Scaled coordinates for an affine initial phase

Definition 70.23 (`st:fd094-2:scaled-phase`). The extensions in the
smoothness fields are ambient germs on both time faces. The eikonal
equation uses the increasing sign and a one-sided derivative at each
face. The Hamiltonian and its two gradients use independent spatial
and momentum variables.
-/

open Filter Metric Set
open scoped ContDiff Manifold Topology Real RealInnerProductSpace Matrix.Norms.Frobenius
  Curvature.Optical.Slab
noncomputable section

namespace Curvature.Exterior

open Angular (Sphere Space)
open Einstein (Mat)
open Optical
open Optical.NormalData (Family Model momentum)
open Weighted.TensorChange (Comparable)

set_option synthInstance.maxSize 3072

structure ScaledPhase (Λ R R₀ S : ℝ) where
  ellipticity : 1 ≤ Λ
  scale : 1 ≤ R
  radius : 1 ≤ R₀
  time : S ∈ Ioc (0:ℝ) 1
  n : ℝ × Space → ℝ
  g : ℝ × Space → Mat 3
  u : Family
  smooth_n : Slab.Smooth (Icc 0 S) n
  smooth_g : Slab.Smooth (Icc 0 S) g
  smooth_u : Slab.SmoothParam Model (Icc 0 S) u
  lapse : ∀ t ∈ Icc 0 S, ∀ x, n (t,x) ∈ Icc (1/2:ℝ) 1
  symmetric : ∀ t ∈ Icc 0 S, ∀ x, (g (t,x)).IsSymm
  metric : ∀ t ∈ Icc 0 S, ∀ x, Comparable (g (t,x)) Λ⁻¹ Λ
  nonzero : ∀ t ∈ Icc 0 S, ∀ x w, momentum u t x w ≠ 0
  equation : ∀ t ∈ Icc 0 S, ∀ x w, HasDerivWithinAt (fun v => u (v,x,w))
    (n (t,x) * √(Star.μ (g (t,x))⁻¹ (momentum u t x w))) (Icc 0 S) t
  affine : ∀ x : Space, R₀ < ‖x‖ → ∀ w : Sphere, u (0,x,w) = ⟪x,w.val⟫

namespace ScaledPhase

def D : Set Space := {Y | 43/64 < ‖Y‖ ∧ ‖Y‖ < 173/64}
def B : Set Space := {Y | 3/4 < ‖Y‖ ∧ ‖Y‖ < 5/2}
def M : Set Space := {P | 1/2 < ‖P‖ ∧ ‖P‖ < 2}

theorem open_D : IsOpen D :=
  (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)

theorem open_B : IsOpen B :=
  (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)

theorem open_M : IsOpen M :=
  (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)

theorem B_subset_D : B ⊆ D :=
  fun _ h => ⟨lt_trans (by norm_num) h.1,lt_trans h.2 (by norm_num)⟩

theorem M_ne {P : Space} (h : P ∈ M) : P ≠ 0 :=
  norm_pos_iff.mp (lt_trans (by norm_num) h.1)

variable {Λ R R₀ S t s : ℝ} (d : ScaledPhase Λ R R₀ S)

def J (_d : ScaledPhase Λ R R₀ S) := Icc (0:ℝ) (S/R)

def a (s : ℝ) (Y : Space) := d.n (R*s,R • Y)
def h (s : ℝ) (Y : Space) := d.g (R*s,R • Y)
def G (s : ℝ) (Y : Space) := (d.h s Y)⁻¹
def ψ (s : ℝ) (Y : Space) (w : Sphere) := R⁻¹ * d.u (R*s,R • Y,w)
def p (s : ℝ) (Y : Space) (w : Sphere) := _root_.gradient (fun X => d.ψ s X w) Y
def q (s : ℝ) (Y : Space) (w : Sphere) := d.p s Y w - w.val

def H (s : ℝ) (Y P : Space) := d.a s Y * √(Star.μ (d.G s Y) P)
def V (s : ℝ) (Y P : Space) := -_root_.gradient (d.H s Y) P
def W (s : ℝ) (Y P : Space) := _root_.gradient (fun X => d.H s X P) Y

/-- In the joint jets the norm on the two triples is the Euclidean square sum. -/
abbrev Pair := WithLp 2 (Space × Space)

def symbol (s : ℝ) (z : Pair) := d.H s z.fst z.snd
def velocity (s : ℝ) (z : Pair) := d.V s z.fst z.snd
def force (s : ℝ) (z : Pair) := d.W s z.fst z.snd

include d

theorem scale_pos : 0 < R := zero_lt_one.trans_le d.scale

theorem end_pos : 0 < S/R := div_pos d.time.1 d.scale_pos

theorem start : 0 ∈ d.J := left_mem_Icc.mpr d.end_pos.le

theorem scaled_time (hs : s ∈ d.J) : R*s ∈ Icc 0 S :=
  ⟨mul_nonneg d.scale_pos.le hs.1,by
    rw [mul_comm]
    exact (le_div_iff₀ d.scale_pos).mp hs.2⟩

theorem unscaled_time (ht : t ∈ Icc 0 S) : t/R ∈ d.J :=
  ⟨div_nonneg ht.1 d.scale_pos.le,div_le_div_of_nonneg_right ht.2 d.scale_pos.le⟩

theorem time_le (hs : s ∈ d.J) : s ≤ 1/R :=
  hs.2.trans (div_le_div_of_nonneg_right d.time.2 d.scale_pos.le)

theorem a_bounds (hs : s ∈ d.J) (Y : Space) : d.a s Y ∈ Icc (1/2:ℝ) 1 :=
  d.lapse _ (d.scaled_time hs) _

theorem h_symmetric (hs : s ∈ d.J) (Y : Space) : (d.h s Y).IsSymm :=
  d.symmetric _ (d.scaled_time hs) _

theorem h_bounds (hs : s ∈ d.J) (Y : Space) : Comparable (d.h s Y) Λ⁻¹ Λ :=
  d.metric _ (d.scaled_time hs) _

theorem h_pos (hs : s ∈ d.J) (Y : Space) : (d.h s Y).PosDef :=
  PhaseInverse.positive (d.h_symmetric hs Y) (d.h_bounds hs Y) d.ellipticity

theorem G_bounds (hs : s ∈ d.J) (Y : Space) : Comparable (d.G s Y) Λ⁻¹ Λ :=
  PhaseInverse.comparable (d.h_symmetric hs Y) (d.h_bounds hs Y) d.ellipticity

theorem G_pos (hs : s ∈ d.J) (Y : Space) : (d.G s Y).PosDef := (d.h_pos hs Y).inv

end ScaledPhase
end Curvature.Exterior
