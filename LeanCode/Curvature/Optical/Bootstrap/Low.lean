import Curvature.Optical.Bootstrap.Low.Optical
import Curvature.Optical.Bootstrap.Low.Hat

/-!
# Low norms on a small face

Lemma `st:fd112-2:low-norms`. For general inputs use
`SmallFace.low`, `SmallFace.quadratic`, `SmallFace.lapse_product`
and `SmallFace.dn_product`. The remaining bounds below act on
the actual smooth optical lists of the same selected geometry.
-/

open Filter MeasureTheory Set Module
open scoped ENNReal ContDiff Topology InnerProductSpace Real
noncomputable section

namespace Curvature.Optical.Bootstrap

open Sharp (X Cutoff xt time slab)
open Sharp.Frame (Leaf SlabField Slab Smooth frameLength basis Basis₂ ListSpace)
open Sharp.Euclidean (energy realSize)
open Heat (Profiles)
open Massive.EnergySpace (smoothCost smoothCost_pos)
open Sobolev (L2Class Hs)

variable {K₀ η s h B : ℝ} {p : Profiles} {C : Cutoff} {q : ℕ}

namespace Low

def linearCost {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (D : Pair →L[ℝ] V) (B : ℝ) := 20 * ‖D‖ * B

def incomingCost (K₀ : ℝ) :=
  2 * (linearCost minus (flat K₀ 2) + linearCost twice (flat K₀ 2))

def traceCost₂ (K₀ B : ℝ) := smoothCost (traceCost K₀) (0+0) * linearCost trace B

def hatCost (K₀ B : ℝ) := smoothCost (traceCost K₀) (0+2) *
  linearCost (Massive.stfProject ℝ) B

theorem linear_bound {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (C : Cutoff) (D : Pair →L[ℝ] V) {f : PlaneEvent → Pair}
    (h : energy s f ≤ ENNReal.ofReal (B*η)) :
    energy s (D ∘ f) ≤ ENNReal.ofReal (linearCost D B * η) := by
  refine (energy_map C D (h.trans_lt ENNReal.ofReal_lt_top)).trans
    ((mul_le_mul_right h _).trans_eq ?_)
  rw [linearCost,mul_assoc (20*‖D‖),ENNReal.ofReal_mul (by positivity : 0 ≤ 20 * ‖D‖),
    ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 20),ENNReal.ofReal_ofNat]

end Low

namespace SmallFace

variable (A : SmallFace C p K₀ h η s)

local notation "D" => ClosedData.cylinder 0 s X

theorem chi_flat :
    energy s (A.setting.list A.setting.χ) ≤ ENNReal.ofReal (Low.flat K₀ 2 * η) :=
  A.flat_size (CutTrace.chi_smooth A.setting) A.chi

theorem incoming_flat :
    energy s (A.setting.list A.setting.χBar) ≤ ENNReal.ofReal (Low.incomingCost K₀ * η) := by
  have he : A.setting.list A.setting.χBar =ᵐ[slab s]
      (Low.minus ∘ A.setting.list A.setting.χ) - (Low.twice ∘ A.setting.list A.setting.kP) :=
    (RaySup.mem_strip s).mono fun _ hz => A.incoming_list hz
  have h₁ := Low.linear_bound C Low.minus A.chi_flat
  have h₂ := Low.linear_bound C Low.twice
    (A.flat_size (CutTrace.kP_smooth A.setting) A.kP)
  rw [Sharp.Euclidean.energy_congr he]
  refine (Low.energy_sub A.duration (h₁.trans_lt ENNReal.ofReal_lt_top)
    (h₂.trans_lt ENNReal.ofReal_lt_top)).trans
      ((mul_le_mul_right (add_le_add h₁ h₂) _).trans_eq ?_)
  have hf := Low.flat_pos K₀ 2
  have hn := A.positive
  rw [Low.incomingCost,mul_assoc,add_mul,ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),
    ENNReal.ofReal_ofNat]
  unfold Low.linearCost
  rw [ENNReal.ofReal_add (by positivity) (by positivity)]

theorem incoming_energy :
    A.setting.energy (A.setting.list A.setting.χBar) ≤
      ENNReal.ofReal (smoothCost (traceCost K₀) (0+2) * Low.incomingCost K₀ * η) := by
  rw [mul_assoc,ENNReal.ofReal_mul (smoothCost_pos _ _).le]
  exact (A.comparison_smooth A.incoming_smooth).2.trans (mul_le_mul_right A.incoming_flat _)

theorem trace_energy {F : SlabField 0 2} (ht : ContDiffOn ℝ ∞ (A.setting.tr F) D)
    (he : energy s (A.setting.list F) ≤ ENNReal.ofReal (B * η)) :
    A.setting.energy (A.setting.list (scalarField (A.setting.tr F))) ≤
      ENNReal.ofReal (Low.traceCost₂ K₀ B * η) := by
  have hh : A.setting.list (scalarField (A.setting.tr F)) =ᵐ[slab s]
      Low.trace ∘ A.setting.list F := (RaySup.mem_strip s).mono fun _ hz => A.trace_list hz
  rw [Low.traceCost₂,mul_assoc,ENNReal.ofReal_mul (smoothCost_pos _ _).le]
  exact (A.comparison_smooth (Low.scalar_smooth ht)).2.trans (mul_le_mul_right
    ((Sharp.Euclidean.energy_congr hh).trans_le (Low.linear_bound C Low.trace he)) _)

theorem hat_energy {F : SlabField 0 2} (hf : Smooth s F)
    (ht : ContDiffOn ℝ ∞ (A.setting.tr F) D)
    (hs : ∀ z ∈ D, ∀ i j, CutTrace.second A.setting F i j z = CutTrace.second A.setting F j i z)
    (he : energy s (A.setting.list F) ≤ ENNReal.ofReal (B * η)) :
    A.setting.energy (A.setting.list (A.removed F)) ≤ ENNReal.ofReal (Low.hatCost K₀ B * η) := by
  have hh : A.setting.list (A.removed F) =ᵐ[slab s]
      Massive.stfProject ℝ ∘ A.setting.list F := (RaySup.mem_strip s).mono fun _ hz =>
        A.removed_list hz (hs _ hz)
  rw [Low.hatCost,mul_assoc,ENNReal.ofReal_mul (smoothCost_pos _ _).le]
  exact (A.comparison_smooth (A.removed_smooth hf ht)).2.trans (mul_le_mul_right
    ((Sharp.Euclidean.energy_congr hh).trans_le (Low.linear_bound C _ he)) _)

theorem tau_energy : A.setting.energy (A.setting.list (scalarField A.tau)) ≤
    ENNReal.ofReal (Low.traceCost₂ K₀ (Low.flat K₀ 2) * η) :=
  A.trace_energy A.setting.τ_smooth A.chi_flat

theorem tauBar_energy : A.setting.energy (A.setting.list (scalarField A.tauBar)) ≤
    ENNReal.ofReal (Low.traceCost₂ K₀ (Low.incomingCost K₀) * η) :=
  A.trace_energy A.tauBar_smooth A.incoming_flat

theorem H_energy : A.setting.energy (A.setting.list A.H) ≤
    ENNReal.ofReal (Low.hatCost K₀ (Low.flat K₀ 2) * η) :=
  A.hat_energy (CutTrace.chi_smooth A.setting) A.setting.τ_smooth
    (fun _ hz => A.outgoing_symm hz) A.chi_flat

theorem HBar_energy : A.setting.energy (A.setting.list A.HBar) ≤
    ENNReal.ofReal (Low.hatCost K₀ (Low.incomingCost K₀) * η) :=
  A.hat_energy A.incoming_smooth A.tauBar_smooth (fun _ hz => A.incoming_symm hz) A.incoming_flat

end SmallFace
end Curvature.Optical.Bootstrap
