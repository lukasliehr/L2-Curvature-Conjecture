import Curvature.Recovery.Datum.Model
import Curvature.Recovery.Order.Dominated
import Curvature.Recovery.Order.LeafArrays
import Curvature.Sequence.Holder

/-!
# Leaf bounds with one constant for all reference forcing data

For Lemma `st:fd178-1:slice`. The scalar inequalities of item (i) of `st:fd178-1:datum` pass to
smooth arrays entry by entry. A leaf bound `‖d^r U‖_p ≲ f` holds on every leaf over the cut with
one constant for all data with the same parameters. On a cut of positive length it is equivalent to
the bound of the mixed norm `L^∞_t L^p`. Two consecutive bounds in `L²` give a bound in `L⁶`, two
consecutive bounds in `L⁶` give a bound in `L^∞`, and the intermediate exponents interpolate.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ContDiff ENNReal NNReal Manifold Topology Curvature.Optical.FixedFace
noncomputable section

universe u₁ u₂ u₃

namespace Curvature.Recovery

open Connection (Level Setting)
open DivCurl (arrayNorm arrayNorm_nonneg arrayNorm_sq)
open Harmonic (X)
open Optical.FixedFace (Dominated)

section Leaf

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M} {t : M → ℝ}
  {C : Setting I g t} {κ : Type*} [Fintype κ] {U : M → κ → ℝ}
  {N : Type*} [TopologicalSpace N] [ChartedSpace X N] [IsManifold 𝓘(ℝ,X) ∞ N]
  [SecondCountableTopology N] [MeasurableSpace N] [BorelSpace N] {s : ℝ} {j : N → M}
  {L : Level I 𝓘(ℝ,X) t s j} {c : ℝ}

theorem card_scale (n : ℕ) (c : ℝ) (a : ℝ≥0∞) :
    (n : ℝ≥0∞) * (ENNReal.ofReal c * a) = ENNReal.ofReal (n * c) * a := by
  rw [ENNReal.ofReal_mul (Nat.cast_nonneg n),ENNReal.ofReal_natCast,mul_assoc]

/-- The first inequality of (i) for a smooth array. -/
theorem ForcingInputs.array_six (hc : ForcingInputs (C.spatial L) (spatialFrame C L) c)
    (hU : SmoothArray I U) (h₀ : levelSize C L 2 U < ⊤ ∨ levelSize C L 6 U < ⊤)
    (h₁ : levelSize C L 2 (grad C U) < ⊤) : levelSize C L 6 U ≤
      ENNReal.ofReal (Fintype.card κ * c) * levelSize C L 2 (grad C U) := by
  rw [← card_scale]
  refine (level_le_norms C L (by norm_num) hU).trans (sum_entries_le fun b => ?_)
  refine (hc.embedding _ (leaf_entry_smooth L hU b) (h₀.imp (memLp_entry C L hU b)
    (memLp_entry C L hU b)) (memLp_slope C L hU b h₁)).trans (mul_le_mul_right ?_ _)
  rw [slope_entry C L hU b]
  exact level_entry_le C L U _ b

/-- The second inequality of (i) for a smooth array. -/
theorem ForcingInputs.array_top (hc : ForcingInputs (C.spatial L) (spatialFrame C L) c)
    (hU : SmoothArray I U) (h₀ : levelSize C L 6 U < ⊤) (h₁ : levelSize C L 6 (grad C U) < ⊤) :
    levelSize C L ⊤ U ≤ ENNReal.ofReal (Fintype.card κ * c) *
      (levelSize C L 6 U + levelSize C L 6 (grad C U)) := by
  rw [← card_scale]
  refine (level_le_norms C L le_top hU).trans (sum_entries_le fun b => ?_)
  refine (hc.bounded _ (leaf_entry_smooth L hU b) (memLp_entry C L hU b h₀)
    (memLp_slope C L hU b h₁)).trans (mul_le_mul_right (add_le_add ?_ ?_) _)
  · exact entry_norm_le C L U b
  · rw [slope_entry C L hU b]
    exact level_entry_le C L U _ b

/-- The third inequality of (i) for a smooth array. -/
theorem ForcingInputs.array_second (hc : ForcingInputs (C.spatial L) (spatialFrame C L) c)
    (hU : SmoothArray I U) (h₀ : levelSize C L 6 U < ⊤) (h₁ : levelSize C L 2 (grad C U) < ⊤)
    (h₂ : levelSize C L 2 (lapField C U) < ⊤) : levelSize C L 2 (jet C 2 U) ≤
      ENNReal.ofReal (Fintype.card κ * c) * levelSize C L 2 (lapField C U) := by
  have hl (b : κ) := laplacian_entry (C := C) (L := L) hU b
  rw [← card_scale]
  refine (level_le_entries C L (by norm_num) hU _).trans (sum_entries_le fun b => ?_)
  have he : levelSize C L 2 (jet C 2 (entryField U b)) =
      eLpNorm (LeafHessian.second (spatialFrame C L) fun x => U (j x) b) 2
        (Harmonic.volumeMeasure (C.spatial L)) :=
    congrArg (eLpNorm · 2 _) (funext fun x => (second_restrict C L (hU b) x).symm)
  refine he.trans_le ((hc.second _ (leaf_entry_smooth L hU b) (memLp_entry C L hU b h₀)
    (memLp_slope C L hU b h₁) ?_).trans (mul_le_mul_right ?_ _))
  · rw [hl b]
    exact memLp_entry C L hU.lapField b h₂
  · rw [hl b]
    exact entry_norm_le C L (lapField C U) b

end Leaf

/-- The norm of an entry is at most the norm of the array. -/
theorem Leaves.mixed_entry_le {J : Time.Interval} {P : J → Type*} [∀ s, MeasurableSpace (P s)]
    {M κ : Type*} [Fintype κ] (ℓ : Leaves J P M) (U : M → κ → ℝ) (b : κ) (q p : ℝ≥0∞) :
    ℓ.mixed q p (single fun y => U y b) ≤ ℓ.mixed q p U := by
  refine eLpNorm_mono_enorm fun s => eLpNorm_mono_real fun x => ?_
  rw [single_length,Real.norm_eq_abs,abs_abs]
  refine abs_le_of_sq_le_sq ?_ (arrayNorm_nonneg _)
  rw [arrayNorm_sq]
  exact Finset.single_le_sum (f := fun b => U (ℓ.map s x) b ^ 2) (fun _ _ => sq_nonneg _)
    (Finset.mem_univ b)

namespace ForcingModel

variable {κ : ForcingConstants} {m : ℕ} {ι ι' : Type*} [Fintype ι] [Fintype ι']

section Single

variable (x : ForcingModel.{u₁,u₂,u₃} κ m) (p : ℝ≥0∞) (r : ℕ) (U : x.M → ι → ℝ)
  (s : x.K.interval)

/-- `TA` -/
abbrev TA : x.M → Fin 3 × Fin 4 × Fin 4 → ℝ := time x.C x.A
/-- `TB` -/
abbrev TB : x.M → Fin 3 × Fin 4 × Fin 4 → ℝ := time x.C x.B'

theorem smooth_TA : SmoothArray x.I x.TA := x.smooth_A.time
theorem smooth_TB : SmoothArray x.I x.TB := x.smooth_B'.time

/-- `‖d^r U‖_{L^p}` on the leaf at the time `s`. -/
def jets : ℝ≥0∞ := x.leaves.slice p (jet x.C r U) s

variable {U} in
theorem slice_congr {V : x.M → ι' → ℝ} (h : ∀ q, arrayNorm (U q) = arrayNorm (V q)) :
    x.leaves.slice p U s = x.leaves.slice p V s :=
  congrArg (eLpNorm · p (x.leaves.measure s)) (funext fun y => h (x.leaves.map s y))

theorem jets_zero : x.jets p 0 U s = x.leaves.slice p U s := x.slice_congr p s (jet_zero x.C)

theorem jets_one : x.jets p 1 U s = x.leaves.slice p (grad x.C U) s :=
  x.slice_congr p s (jet_one x.C)

theorem jets_jet (i : ℕ) : x.jets p i (jet x.C r U) s = x.jets p (i + r) U s :=
  x.slice_congr p s fun q => (jet_add x.C i r q).symm

theorem jets_grad : x.jets p r (grad x.C U) s = x.jets p (r + 1) U s :=
  x.slice_congr p s (jet_grad (C := x.C) U r)

theorem grad_jets : x.leaves.slice p (grad x.C (jet x.C r U)) s = x.jets p (r + 1) U s :=
  x.slice_congr p s fun q => (grad_jet x.C r q).trans (by rw [Nat.add_comm])

/-- The cut has length at most one. -/
theorem width_le : volume x.K.interval.carrier ≤ 1 := by
  refine (measure_mono x.K.subset).trans ?_
  change volume (Icc (0:ℝ) x.S) ≤ 1
  rw [Real.volume_Icc]
  exact ENNReal.ofReal_le_one.mpr x.P.width

theorem H_mono : Monotone x.H' := fun _ _ h => add_le_add (x.N_mono h) (x.D_mono h)

theorem N_le_H (j : ℕ) : x.N j ≤ x.H' j := le_self_add

theorem D_le_H (j : ℕ) : x.D j ≤ x.H' j := le_add_self

theorem eta_le_H (j : ℕ) : ENNReal.ofReal x.η ≤ x.H' j := (x.eta_le_D j).trans (x.D_le_H j)

theorem eta_le_one : ENNReal.ofReal x.η ≤ 1 := ENNReal.ofReal_le_one.mpr x.datum.small

end Single

/-- `‖d^r U‖_{L^p} ≲ f` on every leaf over the cut, with one constant for all data. -/
def LeafBound (p : ℝ≥0∞) (r : ℕ) (U : ∀ x : ForcingModel.{u₁,u₂,u₃} κ m, x.M → ι → ℝ)
    (f : ForcingModel.{u₁,u₂,u₃} κ m → ℝ≥0∞) : Prop :=
  (fun y : Σ x : ForcingModel.{u₁,u₂,u₃} κ m, x.K.interval => y.1.jets p r (U y.1) y.2) ≲
    fun y => f y.1

namespace LeafBound

variable {p : ℝ≥0∞} {r : ℕ} {U : ∀ x : ForcingModel.{u₁,u₂,u₃} κ m, x.M → ι → ℝ}
  {f f' : ForcingModel.{u₁,u₂,u₃} κ m → ℝ≥0∞}

theorem weaken (h : LeafBound p r U f) (hf : ∀ x, f x ≤ f' x) : LeafBound p r U f' :=
  Dominated.le_right h fun y => hf y.1

theorem lt_top (h : LeafBound p r U f) {x : ForcingModel.{u₁,u₂,u₃} κ m} (hf : f x < ⊤)
    (s : x.K.interval) : x.jets p r (U x) s < ⊤ := by
  obtain ⟨c,hc⟩ := h
  exact (hc ⟨x,s⟩).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hf)

theorem of_real (c : ℝ) (h : ∀ (x : ForcingModel.{u₁,u₂,u₃} κ m) s,
    x.jets p r (U x) s ≤ ENNReal.ofReal c * f x) : LeafBound p r U f :=
  Dominated.of_real c fun y => h y.1 y.2

theorem of_le (h : ∀ (x : ForcingModel.{u₁,u₂,u₃} κ m) s, x.jets p r (U x) s ≤ f x) :
    LeafBound p r U f := Dominated.of_le fun y => h y.1 y.2

/-- A leaf bound is a bound for every mixed norm. -/
theorem mixed (h : LeafBound p r U f) (q : ℝ≥0∞) :
    (fun x : ForcingModel.{u₁,u₂,u₃} κ m => x.leaves.mixed q p (jet x.C r (U x))) ≲ f := by
  obtain ⟨c,hc⟩ := h
  exact ⟨c,fun x => (x.leaves.mixed_le_sup x.width_le q p _).trans
    (iSup_le fun s => hc ⟨x,s⟩)⟩

/-- A bound of the mixed norm of an intersection with the time exponent `∞` holds on every leaf. -/
theorem of_meet {ps : List ℝ≥0∞} (hU : ∀ x, SmoothArray x.I (U x)) (hp : 1 ≤ p) (hm : p ∈ ps)
    (h : (fun x : ForcingModel.{u₁,u₂,u₃} κ m => x.leaves.mixedMeet (jet x.C r (U x)) ⊤ ps) ≲ f) :
    LeafBound p r U f := by
  obtain ⟨c,hc⟩ := h
  exact ⟨c,fun y => (y.1.P.slab.slice_le_top y.1.P.chart y.1.K y.1.datum.long
    ((hU y.1).jet r).continuous hp hm y.2).trans (hc y.1)⟩

theorem of_mixed (hU : ∀ x, SmoothArray x.I (U x)) (hp : 1 ≤ p)
    (h : (fun x : ForcingModel.{u₁,u₂,u₃} κ m => x.leaves.mixed ⊤ p (jet x.C r (U x))) ≲ f) :
    LeafBound p r U f :=
  of_meet (ps := [p]) hU hp (List.mem_singleton_self p)
    (h.le_of fun x => (x.leaves.mixedMeet_single ⊤ p).le)

/-- Two consecutive bounds in `L²` give a bound in `L⁶`. The array itself only has to be in `L²` or
in `L⁶`. -/
theorem six (hU : ∀ x, SmoothArray x.I (U x)) (h : LeafBound 2 (r + 1) U f) (hf : ∀ x, f x < ⊤)
    (h₀ : ∀ (x : ForcingModel.{u₁,u₂,u₃} κ m) s,
      x.jets 2 r (U x) s < ⊤ ∨ x.jets 6 r (U x) s < ⊤) : LeafBound 6 r U f := by
  have h' : (fun y : Σ x : ForcingModel.{u₁,u₂,u₃} κ m, x.K.interval =>
    y.1.jets 2 (r + 1) (U y.1) y.2) ≲ fun y => f y.1 := h
  refine Dominated.trans ?_ h'
  refine .of_real (Fintype.card ((Fin r → Fin 3) × ι) * κ.low) fun y => ?_
  have h₁ := h.lt_top (hf y.1) y.2
  rw [← grad_jets] at h₁ ⊢
  exact (y.1.datum.inputs y.2).array_six ((hU y.1).jet r) (h₀ y.1 y.2) h₁

/-- Two consecutive bounds in `L⁶` give a bound in `L^∞`. -/
theorem top (hU : ∀ x, SmoothArray x.I (U x)) (h₀ : LeafBound 6 r U f)
    (h₁ : LeafBound 6 (r + 1) U f) (hf : ∀ x, f x < ⊤) : LeafBound ⊤ r U f := by
  have h' : (fun y : Σ x : ForcingModel.{u₁,u₂,u₃} κ m, x.K.interval =>
    y.1.jets 6 r (U y.1) y.2 + y.1.jets 6 (r + 1) (U y.1) y.2) ≲ fun y => f y.1 :=
      Dominated.add (w := fun y : Σ x : ForcingModel.{u₁,u₂,u₃} κ m, x.K.interval => f y.1) h₀ h₁
  refine Dominated.trans ?_ h'
  refine .of_real (Fintype.card ((Fin r → Fin 3) × ι) * κ.low) fun y => ?_
  have h₂ := h₁.lt_top (hf y.1) y.2
  rw [← grad_jets] at h₂ ⊢
  exact (y.1.datum.inputs y.2).array_top ((hU y.1).jet r) (h₀.lt_top (hf y.1) y.2) h₂

/-- Interpolation between two exponents. -/
theorem between {p₀ p₁ : ℝ≥0∞} {θ : ℝ} (hU : ∀ x, SmoothArray x.I (U x)) (h₀ : LeafBound p₀ r U f)
    (h₁ : LeafBound p₁ r U f) (hθ : θ ∈ Icc (0:ℝ) 1)
    (he : ENNReal.ofReal (1 - θ) / p₀ + ENNReal.ofReal θ / p₁ = p⁻¹) : LeafBound p r U f := by
  have h := ((h₀.rpow (sub_nonneg.mpr hθ.2)).mul (h₁.rpow hθ.1)).le_right
    (w := fun y => f y.1) fun y => (le_of_eq (by
      rw [← ENNReal.rpow_add_of_nonneg _ _ (sub_nonneg.mpr hθ.2) hθ.1,sub_add_cancel,
        ENNReal.rpow_one]))
  refine h.le_of fun y => ?_
  have hm : Measurable fun z : X => arrayNorm (jet y.1.C r (U y.1) (y.1.leaves.map y.2 z)) :=
    level_measurable (y.1.P.slab.level _).smooth.continuous ((hU y.1).jet r)
  exact Sequence.interpolation hm.norm hθ he

end LeafBound

end ForcingModel

end Curvature.Recovery
