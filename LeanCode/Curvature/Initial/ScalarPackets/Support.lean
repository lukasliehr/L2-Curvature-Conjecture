import Curvature.Initial.ScalarPackets.Tests

/-!
# Frequency supports and square integrability from (P1)

Lemma `st:scalar-assembly:counting` (iv), and the disjoint-support
assertion of (v). The support computation works at any angular width.
-/

open Filter MeasureTheory Set Metric
open scoped ENNReal Real InnerProductSpace
noncomputable section

namespace Curvature.Initial.ScalarAssembly
open Angular (Sphere Space)
open Bounds (D Bounded)
open Inversion (Seed Sign)
open Parabolic.Graph (Field)
open Differentiate (unit)

namespace AngleSupport
variable {f g : D} {A B : Set Sphere}

theorem mono (hf : AngleSupport f A) (h : A ⊆ B) : AngleSupport f B :=
  Filter.Eventually.mono hf fun _ he hn => he (mt (@h _) hn)

theorem nonempty (hf : AngleSupport f A) (hn : f ≠ 0) : A.Nonempty := by
  by_contra he
  apply hn
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [hf,Lp.coeFn_zero ℂ 2 volume] with ξ h hz
  exact (h (fun hw => he ⟨_,hw⟩)).trans hz.symm

theorem orthogonal (hf : AngleSupport f A) (hg : AngleSupport g B) (hd : Disjoint A B) :
    ⟪g.val,f.val⟫_ℂ = 0 := by
  rw [L2.inner_def]
  apply integral_eq_zero_of_ae
  filter_upwards [hf,hg] with ξ h k
  by_cases hx : unit ξ ∈ A
  · rw [k (disjoint_left.mp hd hx),inner_zero_left]
    rfl
  rw [h hx,inner_zero_right]
  rfl

end AngleSupport

namespace Partitions
variable (P : Partitions) (h : Width)

theorem piece_support (i : P.Label h) (f : D) : AngleSupport (P.piece h i f)
    (tsupport (P.alpha.weight i.1) ∩ cap i.2.val (P.C * h.val)) := by
  filter_upwards [P.piece_ae h i f,Measure.ae_ne volume (0:Space)] with ξ he hz hn
  rw [he,angular,if_neg hz]
  suffices h0 : P.weight h i (unit ξ) = 0 by rw [h0,zero_smul]
  by_contra hne
  obtain ⟨hl,hr⟩ := mul_ne_zero_iff.mp hne
  exact hn ⟨subset_tsupport _ hl,(P.fine h).eta.support i.2 (subset_tsupport _ hr)⟩

theorem piece_cap (i : P.Label h) (f : D) :
    AngleSupport (P.piece h i f) (cap i.2.val (P.C * h.val)) :=
  (P.piece_support h i f).mono inter_subset_right

theorem piece_data {Λ B : ℝ} (hΛ : 1 ≤ Λ) {f : D} (hf : f ∈ band Λ B)
    (i : P.Label (width hΛ)) :
    P.piece (width hΛ) i f ∈ band Λ B ∧ AngleSupport (P.piece (width hΛ) i f)
      (tsupport (P.alpha.weight i.1) ∩ cap i.2.val (P.C * (width hΛ).val)) :=
  ⟨P.piece_band _ hf i,P.piece_support _ i f⟩

theorem disjoint_caps {L : ℕ} (hL : P.valid L) {i j : P.Label h}
    (hd : (L:ℝ) * h.val < P.separation h i j) :
    Disjoint (cap i.2.val (P.C * h.val)) (cap j.2.val (P.C * h.val)) := by
  apply disjoint_left.mpr
  intro w hi hj
  unfold separation at hd
  linarith [mem_closedBall.mp hi,mem_closedBall.mp hj,dist_triangle_left i.2.val j.2.val w,
    mul_le_mul_of_nonneg_right (show 2 * P.C ≤ (L:ℝ) from hL) h.property.1.le]

theorem piece_orthogonal {L : ℕ} (hL : P.valid L) {i j : P.Label h}
    (hd : (L:ℝ) * h.val < P.separation h i j) (f : D) :
    ⟪(P.piece h j f).val,(P.piece h i f).val⟫_ℂ = 0 :=
  (P.piece_cap h i f).orthogonal (P.piece_cap h j f) (P.disjoint_caps h hL hd)

end Partitions

namespace P1
variable {g : Field} {u : Seed} {R₀ : ℝ} {a : Phase g u R₀}
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [MeasurableSpace E] [BorelSpace E] {σ : Sign}
    {b : Space × Sphere → E} {hb : Bounded b} {P : Partitions} {B D₀ Λ : ℝ}
    (H : P1 a σ hb P B D₀)
include H

theorem mem (hΛ : 1 ≤ Λ) (ν : Sphere) {f : D} (hf : f ∈ band Λ B)
    (hs : AngleSupport f (cap ν (P.C * (width hΛ).val))) :
    MemLp (a.T σ hb f) 2 volume :=
  mem_of_extended ENNReal.ofReal_lt_top (H.bound hΛ ν hf hs)

theorem piece_bound (hΛ : 1 ≤ Λ) {f : D} (hf : f ∈ band Λ B)
    (i : P.Label (width hΛ)) :
    extended (a.T σ hb (P.piece (width hΛ) i f)) ≤
      ENNReal.ofReal D₀ * ‖(P.piece (width hΛ) i f).val‖ₑ :=
  H.bound hΛ i.2.val (P.piece_band _ hf i) (P.piece_cap _ i f)

theorem piece_mem (hΛ : 1 ≤ Λ) {f : D} (hf : f ∈ band Λ B)
    (i : P.Label (width hΛ)) : MemLp (a.T σ hb (P.piece (width hΛ) i f)) 2 volume :=
  mem_of_extended ENNReal.ofReal_lt_top (H.piece_bound hΛ hf i)

theorem coarse_mem (hΛ : 1 ≤ Λ) {f : D} (hf : f ∈ band Λ B) (s : Fin P.N) :
    MemLp (a.T σ hb (P.coarse s f)) 2 volume := by
  rw [← P.sum_fine (width hΛ) s f,map_sum]
  exact memLp_finsetSum' _ fun ν _ => H.piece_mem hΛ hf (s,ν)

theorem band_mem (hΛ : 1 ≤ Λ) {f : D} (hf : f ∈ band Λ B) :
    MemLp (a.T σ hb f) 2 volume := by
  rw [← P.sum_piece (width hΛ) f,map_sum]
  exact memLp_finsetSum' _ fun i _ => H.piece_mem hΛ hf i

end P1
end Curvature.Initial.ScalarAssembly
