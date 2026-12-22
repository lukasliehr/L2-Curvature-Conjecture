import Curvature.Calculus.ClosedFlow.Extensions
import Curvature.Exterior.Momentum.Differentiation
import Curvature.Exterior.Momentum.Partition
import Curvature.Exterior.GraphJets.Model.Cartesian
import Curvature.Extension.Ball.Comparison
import Curvature.Initial.Annulus.Input

/-!
# Norms and endpoint regularity for a spatial trajectory

Lemma 70.18 (`st:fd094-1:trajectory`). The smoothness assumption is
on the interior with continuous extensions of all derivatives. The
closed-interval calculus identifies the actual jets of the maps on
the two time faces. The output norm sums separate coordinate suprema.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal ContDiff Topology
noncomputable section

namespace Curvature.Exterior.Trajectory

open Harmonic (X)
open Optical.JetProducts (jet term)
open Extension.Classical (classicalPartial)
open Weighted (JetIndex)
open Initial.Annulus (cNorm)

abbrev Field := ℝ × X → X

def outer := ball (0:X) (1/8)
def inner := ball (0:X) (1/16)

def slice (F : Field) (t : ℝ) (x : X) := F (t,x)

def Extends (s : ℝ) (O : Set X) (F : Field) : Prop :=
  ContinuousOn F (Icc 0 s ×ˢ O) ∧ ContDiffOn ℝ ∞ F (Ioo 0 s ×ˢ O) ∧
  ∀ j : ℕ, ∃ G, ContinuousOn G (Icc 0 s ×ˢ O) ∧
    EqOn G (iteratedFDeriv ℝ (j+1) F) (Ioo 0 s ×ˢ O)

theorem Extends.closed {s : ℝ} {O : Set X} {F : Field} (h : Extends s O F)
    (hs : 0 < s) (ho : IsOpen O) : ContDiffOn ℝ ∞ F (Icc 0 s ×ˢ O) :=
  Calculus.ClosedFlow.smooth_of_extensions hs ho h.1 h.2.1 h.2.2

structure Flow (s : ℝ) (W Z : Field) : Prop where
  time : s ∈ Ioc (0:ℝ) 2
  field : ContDiffOn ℝ ∞ W (Icc 0 s ×ˢ outer)
  path : ContDiffOn ℝ ∞ Z (Icc 0 s ×ˢ inner)
  maps : ∀ t ∈ Icc 0 s, MapsTo (slice Z t) inner outer
  initial : ∀ y ∈ inner, Z (0,y) = y
  equation : ∀ t ∈ Ioo 0 s, ∀ y ∈ inner, HasDerivAt (fun v => Z (v,y)) (W (t,Z (t,y))) t

section Conversion

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : X → E} {x : X} {D : Set X} {m : ℕ} {a : ℝ}

theorem jet_of_cNorm (hf : ContDiffAt ℝ ∞ f x) (hx : x ∈ D)
    (ha : 0 ≤ a) (hb : cNorm D m f ≤ ENNReal.ofReal a) :
    jet m f x ≤ 3^m * a := by
  refine GraphJets.Model.of_partials (by decide : 1 ≤ 3) hf ha ?_
  intro α hα
  let i : JetIndex m := ⟨α,Sobolev.mem_indices.mpr hα⟩
  apply (ENNReal.ofReal_le_ofReal_iff ha).mp
  rw [ofReal_norm]
  exact (le_iSup₂_of_le x hx le_rfl).trans
    ((Finset.single_le_sum (f := fun β : JetIndex m => ⨆ z ∈ D, ‖classicalPartial β.val f z‖ₑ)
      (fun _ _ => zero_le) (Finset.mem_univ i)).trans hb)

theorem cNorm_of_jet (ho : IsOpen D) (hf : ContDiffOn ℝ ∞ f D)
    (hb : ∀ x ∈ D, jet m f x ≤ a) :
    cNorm D m f ≤ ENNReal.ofReal (Fintype.card (JetIndex m)*a) := by
  rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_natCast,← nsmul_eq_mul,
    ← Finset.card_univ,← Finset.sum_const]
  refine Finset.sum_le_sum fun α _ => iSup₂_le fun y hy => ?_
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal
    ((Extension.Ball.coordinate_le_iteratedFDeriv α.val (hf.contDiffAt (ho.mem_nhds hy))).trans
      ((term (Weighted.mem_indices.mp α.property)).trans (hb y hy)))

end Conversion

variable {s : ℝ} {W Z : Field} {j : ℕ}

def velocity (W Z : Field) (z : ℝ × X) := W (z.1,Z z)

def variation (F : Field) (y : X) (u : Fin j → X) (t : ℝ) :=
  iteratedFDeriv ℝ j (slice F t) y u

namespace Flow

variable (h : Flow s W Z) {y : X} {t : ℝ}
include h

theorem velocity_smooth : ContDiffOn ℝ ∞ (velocity W Z) (Icc 0 s ×ˢ inner) :=
  h.field.comp (contDiffOn_fst.prodMk h.path) fun _ hz => ⟨hz.1,h.maps _ hz.1 hz.2⟩

theorem path_smooth (ht : t ∈ Icc 0 s) : ContDiffOn ℝ ∞ (slice Z t) inner :=
  Momentum.smooth_parameter h.path ht

theorem velocity_derivative (ht : t ∈ Ioo 0 s) (hy : y ∈ inner) (u : Fin j → X) :
    HasDerivAt (variation Z y u) (variation (velocity W Z) y u t) t :=
  Momentum.derivative_parameter isOpen_Ioo isOpen_ball
    (h.path.mono (prod_mono Ioo_subset_Icc_self Subset.rfl)) ht hy (h.equation t ht) u

theorem path_continuous (hy : y ∈ inner) (u : Fin j → X) :
    ContinuousOn (variation Z y u) (Icc 0 s) :=
  Momentum.continuous_parameter isOpen_ball h.path hy u

theorem velocity_continuous (hy : y ∈ inner) (u : Fin j → X) :
    ContinuousOn (variation (velocity W Z) y u) (Icc 0 s) :=
  Momentum.continuous_parameter isOpen_ball h.velocity_smooth hy u

theorem initial_jet (hy : y ∈ inner) (j : ℕ) :
    iteratedFDeriv ℝ j (slice Z 0) y = iteratedFDeriv ℝ j id y := by
  have he : slice Z 0 =ᶠ[𝓝 y] id := (isOpen_ball.eventually_mem hy).mono fun _ hz =>
    h.initial _ hz
  exact (he.iteratedFDeriv ℝ j).eq_of_nhds

end Flow
end Curvature.Exterior.Trajectory
