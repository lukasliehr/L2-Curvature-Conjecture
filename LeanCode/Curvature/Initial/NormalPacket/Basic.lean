import Curvature.Initial.SelectedStrip
import Curvature.Initial.NormalLapseEstimate

/-!
# The five normal-lapse norms on a fixed strip

For `st:PI-nabla2a:forced-strip:packet`, the trace term uses
the ordinary closed-interval supremum. The two area terms are
essential suprema in time and the Nq restrictions use every leaf.
-/

open Filter MeasureTheory Metric Set Matrix
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.NormalPacket
open Parabolic.Graph (Field Ambient Label Plane Φ slope speed strip)
open Angular (Sphere)
open Annulus (Parameters CutoffInput)
open Extension.Classical (Setup Matrix3)
open Local (rotate)
open Continuity (times box Incoming Prepared)
open Sobolev (axis)
open SelectedStrip (Preparation)
open Continuity (Na area leafSup incoming_prefix)
open NormalLapseEstimate (Nq L)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false

variable {c : Extension.Classical.Choices} {A : Setup c} {p : Parameters A}

def essential (g : Field) (f : Label → ℝ) (q : ℝ≥0∞) (v : Label → ℝ) :=
  eLpNorm (fun s => eLpNorm (fun y => v (s,y)) q (area g f s)) ⊤ (PlanarHeat.measure 2)

def total (cap : ℝ) (g : Field) (f dt : Label → ℝ) :=
  BranchEnergy.top 2 (1/2) (Function.curry (Na cap g f dt)) +
  BranchEnergy.mixed 2 1 (Function.curry (Na cap g f dt)) +
  BranchEnergy.mixed 2 (-1/2) (Function.curry (Nq cap g f dt)) +
  essential g f 2 (Na cap g f dt) + essential g f 4 (Na cap g f dt)

structure Result (cap : ℝ) (g : Field) (f dt : Label → ℝ) (C ε : ℝ) : Prop where
  bound : total cap g f dt ≤ ENNReal.ofReal (C * ε)
  mem : ∀ s ∈ times 2, MemLp (fun y => Nq cap g f dt (s,y)) 2 (area g f s)

theorem essential_le (g : Field) (f : Label → ℝ) (q : ℝ≥0∞) (v : Label → ℝ) :
    essential g f q v ≤ leafSup 2 g f q v := by
  rw [essential,eLpNorm_exponent_top]
  refine eLpNormEssSup_le_of_ae_enorm_bound ?_
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Icc] with t ht
  rw [enorm_eq_self]
  exact le_iSup_of_le t (le_iSup_of_le ht le_rfl)

theorem total_le (cap : ℝ) (g : Field) (f dt : Label → ℝ) :
    total cap g f dt ≤ NormalLapseEstimate.total 2 cap g f dt := by
  unfold total NormalLapseEstimate.total
  exact le_trans (add_le_add (add_le_add le_rfl (essential_le _ _ _ _))
    (essential_le _ _ _ _)) le_self_add

theorem of_result {cap d ε A : ℝ} {g : Field} {f dt : Label → ℝ}
    (h : NormalLapseEstimate.Result 2 cap d ε g f dt A)
    (ha : 1 ≤ A) (he : 0 ≤ ε) (hd : 1 ≤ d) (hs : ε ≤ (d^5)⁻¹) :
    Result cap g f dt (2*A) ε := by
  have hp := zero_lt_one.trans_le hd
  have hl : d^4 * ε ≤ 1 :=
    (mul_le_mul (pow_le_pow_right₀ hd (by decide : 4 ≤ (5:ℕ))) hs he
      (by positivity)).trans_eq (mul_inv_cancel₀ (by positivity))
  have hb : L d ε ≤ 2 * ε := mul_le_mul_of_nonneg_right (by linarith) he
  refine ⟨(total_le ..).trans (h.bound.trans (ENNReal.ofReal_le_ofReal ?_)),
    fun s ht => (h.mem s ht).2⟩
  exact (mul_le_mul_of_nonneg_left hb (zero_le_one.trans ha)).trans_eq (by ring)

abbrev Member (P : Preparation p) (D : CutoffInput p) :=
  Strip.Uniform D.d.η.toReal P.D₀ P.CL P.CG D.g D.k

def cap {P : Preparation p} {D : CutoffInput p} (U : Member P D) (Q : Matrix3)
    (hQ : Qᵀ*Q = 1) :=
  (incoming_prefix (U.member Q hQ).graph (right_mem_Icc.mpr (by norm_num))
    (U.member Q hQ).later).cap

def Statement (P : Preparation p) (D : CutoffInput p) (U : Member P D) (C : ℝ) :=
  ∀ (Q : Matrix3) (hQ : Qᵀ*Q = 1),
    Result (cap U Q hQ) (rotate Q D.g)
      (U.member Q hQ).graph.solution.f (U.member Q hQ).graph.solution.dt C D.d.η.toReal

end Curvature.Initial.NormalPacket
