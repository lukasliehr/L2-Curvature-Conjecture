import Curvature.Registration.Physical.Frames
import Curvature.Registration.Physical.Leaves
import Curvature.Registration.Background

/-!
# Physical slab in the forward clock

`st:registration:slab`. The time subtype is the entire physical interval.
The shifted clock, labelled flow, full level charts and the Cauchy
property are transported together to the interval beginning at zero.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped Manifold ContDiff Topology
noncomputable section

namespace Curvature.Registration

open Harmonic (X)
open Temporal (Leaf inclusion)
local notation "S" => 𝓘(ℝ,X)

namespace Physical

variable {E H M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    [TopologicalSpace N] [ChartedSpace X N]
    [T2Space M] [SecondCountableTopology M] [T2Space N] [SecondCountableTopology N]
    [ConnectedSpace N] [IsManifold 𝓘(ℝ,X) ∞ N]
    {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M}
    {J : Time.Domain} {t : M → ℝ} {F : ℝ × N → M} {a b : ℝ} {γ : BilinearField S N}
    [∀ s : J, ChartedSpace X (Leaf J t s)] [∀ s : J, IsManifold S ∞ (Leaf J t s)]
    (h : Physical I g J t F a b γ)


def forward : Time.Forward where
  carrier := Icc 0 (b-a)
  connected := ordConnected_Icc
  proper := by
    have H := sub_pos.mpr h.lt
    exact ⟨0,left_mem_Icc.mpr H.le,b-a,right_mem_Icc.mpr H.le,H⟩
  zero := left_mem_Icc.mpr (sub_nonneg.mpr h.lt.le)
  nonneg := fun _ hx => hx.1
  positive := ⟨b-a,right_mem_Icc.mpr (sub_nonneg.mpr h.lt.le),sub_pos.mpr h.lt⟩

theorem forward_carrier : h.forward.carrier = Icc 0 (b-a) := rfl

def shift : Change J h.forward.toDomain where
  e := Homeomorph.subRight a
  slope := 1
  sign := Or.inl rfl
  mem s := by
    rw [h.interval,Homeomorph.subRight_apply]
    change s ∈ Icc a b ↔ s-a ∈ Icc 0 (b-a)
    rw [mem_Icc,mem_Icc,sub_nonneg,sub_le_sub_iff_right]
  smooth := contDiff_id.sub contDiff_const
  derivative s := (hasDerivAt_id' s).sub_const a
  inverse s := (hasDerivAt_id' s).add_const a

def clockValue (p : M) : h.forward := h.shift.index ⟨t p,h.space.slab.values p⟩

theorem clockValue_real (p : M) : (h.clockValue p).val = t p - a := rfl

theorem forward_index (s : J) : (h.shift.index s).val = s.val - a := rfl

theorem clockValue_iff (p : M) (s : J) :
    h.clockValue p = h.shift.index s ↔ t p = s.val := by
  rw [Subtype.ext_iff,h.clockValue_real,h.forward_index,sub_left_inj]

theorem clock_hit (p : M) (s : J) :
    t p - a = (h.shift.index s).val ↔ t p = s.val := by
  rw [h.forward_index,sub_left_inj]

theorem shift_clock_apply (p : M) : h.shift.clock t p = t p - a := rfl

theorem shift_labels_apply (s : ℝ) (z : N) : h.shift.labels F (s,z) = F (s+a,z) := rfl

theorem translate :
    letI := h.shift.charts (t := t)
    letI := h.shift.manifold (t := t)
    Physical I g h.forward.toDomain (h.shift.clock t)
      (h.shift.labels F) 0 (b-a) γ :=
  Change.physical h h.shift h.forward_carrier

include h in
theorem translate_clock (p : M) :
    mvfderiv I (fun z => t z - a) p = mvfderiv I t p ∧
    gradient I g (fun z => t z - a) p = gradient I g t p ∧
    lapse I g (fun z => t z - a) p = lapse I g t p ∧
    normal I g (fun z => t z - a) p = normal I g t p := by
  have hc := h.space.slab.clock
  exact ⟨(h.shift.d_clock hc p).trans (one_smul ℝ _),
    (h.shift.gradient_eq hc p).trans (one_smul ℝ _),h.shift.lapse_eq hc p,
    (h.shift.normal_eq hc p).trans (one_smul ℝ _)⟩

theorem translate_smooth (hs : h.Smooth) :
    letI := h.shift.charts (t := t)
    letI := h.shift.manifold (t := t)
    h.translate.Smooth := by
  letI := h.shift.charts (t := t)
  letI := h.shift.manifold (t := t)
  exact h.translate.smooth_of_clock (h.shift.smooth_clock hs.1.clock)

theorem translate_vacuum (hv : h.Vacuum) :
    letI := h.shift.charts (t := t)
    letI := h.shift.manifold (t := t)
    h.translate.Vacuum := hv

end Physical
end Curvature.Registration
