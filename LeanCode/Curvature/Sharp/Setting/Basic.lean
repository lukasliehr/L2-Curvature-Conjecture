import Curvature.Heat.Bands.Cutoff
import Curvature.Sobolev.Interpolation
import Curvature.Sobolev.OrderZero

/-!
# Plane, slab and Fourier conventions

Definition 23.1 (`st:sharp-a:setting`). The order-indexed spaces use
the same unweighted frequency representatives. Time is restricted
at the measure level and the underlying plane has Borel volume.
-/

open Filter MeasureTheory Set TopologicalSpace FourierTransform
open scoped ENNReal ContDiff Topology Real ComplexConjugate SchwartzMap
noncomputable section

namespace Curvature.Sharp

open Sobolev (Domain L2Class Hs weight Complexified)

abbrev X := Domain 2
abbrev H (s : ℝ) (E : Type*) [NormedAddCommGroup E] := Hs s 2 E
abbrev Cutoff := Heat.Bands.Cutoff

def time (T : ℝ) : Measure ℝ := volume.restrict (Icc 0 T)
def slab (T : ℝ) : Measure (ℝ × X) := (time T).prod volume

instance (T : ℝ) : IsFiniteMeasure (time T) := by
  unfold time
  exact isFiniteMeasure_restrict.mpr measure_Icc_lt_top.ne

theorem time_mass (T : ℝ) : time T univ = ENNReal.ofReal T := by
  rw [time,Measure.restrict_apply_univ,Real.volume_Icc,sub_zero]

variable {E : Type*} [NormedAddCommGroup E]

/-- First the plane norm, then time. -/
def tx (T : ℝ) (q p : ℝ≥0∞) (u : ℝ × X → E) :=
  eLpNorm (fun t => eLpNorm (fun x => u (t,x)) p volume) q (time T)

/-- First time, then the plane norm. -/
def xt (T : ℝ) (p q : ℝ≥0∞) (u : ℝ × X → E) :=
  eLpNorm (fun x => eLpNorm (fun t => u (t,x)) q (time T)) p volume

def Q (T : ℝ) (u : ℝ × X → E) := xt T ⊤ 2 u

/-- An extended Sobolev size on a common Fourier representative. -/
def hSize [NormedSpace ℝ E] (s : ℝ) (h : X → E) :=
  eLpNorm (fun ξ => weight ξ ^ s • h ξ) 2 volume

theorem hSize_congr [NormedSpace ℝ E] {h k : X → E} (s : ℝ) (he : h =ᵐ[volume] k) :
    hSize s h = hSize s k :=
  eLpNorm_congr_ae (he.mono fun _ hξ => congrArg (_ • ·) hξ)

variable [InnerProductSpace ℂ E] {s : ℝ}

theorem hSize_frequency (f : H s E) : hSize s f.frequency = ‖f‖ₑ := by
  simp only [hSize,Hs.recover]
  exact (Lp.enorm_def f.stored).symm

theorem finite_iff {h : X → E} (hm : AEStronglyMeasurable h volume) :
    hSize s h < ⊤ ↔ ∃! f : H s E, f.frequency =ᵐ[volume] h := by
  constructor
  · intro hn
    exact Hs.existsUnique_of_frequency ⟨Sobolev.weighted_measurable s hm,hn⟩
  rintro ⟨f,hf,_⟩
  rw [← hSize_congr s hf,hSize_frequency]
  exact enorm_lt_top

end Curvature.Sharp
