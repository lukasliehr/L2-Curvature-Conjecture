import Curvature.Registration.Pair.Prepare
import Curvature.Registration.WaveHit

/-!
# Uniform registration along pairs of normal segments

Lemma 138.3, `st:fd217-1:registration`. Both orientations of comparison
use the same compact neighbourhoods, the same time bounds and, for
each exterior label, the same translated model. The real time a can
be any positive point of the two forward clock intervals.
-/

open Filter MeasureTheory Set IsManifold Manifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Registration.WaveHit
open Harmonic (X)
open Temporal (Leaf)
open Scalar (Target)
open Einstein.Cap (Half)

local notation "S" => 𝓘(ℝ,X)
local notation "I" => (𝓡∂ 4)

variable {M M' : Type*} [TopologicalSpace M] [TopologicalSpace M']
    [ChartedSpace Half M] [ChartedSpace Half M']
    [IsManifold I ∞ M] [IsManifold I ∞ M']
    [T2Space M] [SecondCountableTopology M] [T2Space M'] [SecondCountableTopology M']
    {D : MaximalData} {J J' : Time.Forward} {g : BilinearField I M} {g' : BilinearField I M'}
    {t : M → ℝ} {ι : D.M → M} {F : ℝ × D.M → M}
    {t' : M' → ℝ} {ι' : D.M → M'} {F' : ℝ × D.M → M'}
    [∀ s : J, ChartedSpace X (Leaf J.toDomain t s)]
    [∀ s : J, IsManifold S ∞ (Leaf J.toDomain t s)]
    [∀ s : J', ChartedSpace X (Leaf J'.toDomain t' s)]
    [∀ s : J', IsManifold S ∞ (Leaf J'.toDomain t' s)]
    (d : Development D I J g t ι F) (d' : Development D I J' g' t' ι' F')
    {a b w A B τ : ℝ}


private theorem of_alternatives (h : Prepared d a b w) (h' : Prepared d' a b w)
    (hlt : ∀ x, Alternative d d' h h' x) : Registered d d' a b w := by
  refine ⟨h.positive,h.width,h.time,h.interval,h.lapse,h.deficit,?_⟩
  intro x s hs
  rcases hlt x with hh | ⟨τ,G,χ,hg,h₁,h₂,hx,h₀⟩
  · exact hh s hs
  exact (wave_hit d d' h.pos h.small h.segment h'.segment hg h₁ h₂ h.upper h'.upper hx h₀
    ⟨hs.1,hs.2.trans h.width⟩ (h.lower x s hs)).mono h.time

theorem registration (hd : d.Smooth) (had : d.Admissible) (hd' : d'.Smooth)
    (had' : d'.Admissible) (ha : 0 < a) (hj : Icc 0 a ⊆ J.carrier)
    (hj' : Icc 0 a ⊆ J'.carrier) (hP : D.P 1 < ⊤) :
    ∃ b w : ℝ, Registered d d' a b w ∧ Registered d' d a b w := by
  obtain ⟨b,w,h,h',ht⟩ := prepare d d' hd had hd' had' ha hj hj' hP
  exact ⟨b,w,of_alternatives d d' h h' (fun x => (ht x).1),
    of_alternatives d' d h' h (fun x => (ht x).2)⟩

/-- The two half-open clocks in the original statement need no
agreement at their upper ends. -/
theorem registration_open (hd : d.Smooth) (had : d.Admissible) (hd' : d'.Smooth)
    (had' : d'.Admissible) {u v : ℝ} (hu : 0 < u) (hv : 0 < v)
    (hj : J.carrier = Ico 0 u) (hj' : J'.carrier = Ico 0 v) (hP : D.P 1 < ⊤) :
    ∃ a b w : ℝ, a < min u v ∧ Registered d d' a b w ∧ Registered d' d a b w := by
  let a := min u v/2
  have ha : 0 < a := half_pos (lt_min hu hv)
  have he : a < min u v := half_lt_self (lt_min hu hv)
  have h₁ : Icc 0 a ⊆ J.carrier := hj.symm ▸ Icc_subset_Ico_right (lt_min_iff.mp he).1
  have h₂ : Icc 0 a ⊆ J'.carrier := hj'.symm ▸ Icc_subset_Ico_right (lt_min_iff.mp he).2
  obtain ⟨b,w,h,h'⟩ := registration d d' hd had hd' had' ha h₁ h₂ hP
  exact ⟨a,b,w,he,h,h'⟩

end Curvature.Registration.WaveHit
