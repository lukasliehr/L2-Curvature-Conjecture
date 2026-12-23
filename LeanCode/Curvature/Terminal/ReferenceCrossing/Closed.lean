import Curvature.LowReference.FramedReference.Result

/-!
# Half bounds on a compact product

For `st:fd180-6:attain`, step 2. Suppose that every provisional product for one prepared input, of
any length `0 < r ≤ 1`, has the half bounds of all reference quantities and of D at its last time.
Then every selected product on `[0,S]`, `S ≤ 1`, is provisional and has the half bounds on every
prefix, including the zero and the last time. The control `Y` of `st:a30-framed-reference:windows`
is continuous with `Y(0) ≤ 1/M ≤ 1/4`. Where `Y ≤ 1` the restrictions are provisional, so `Y ≤ 1/2`
there, and Y does not take the value one.
-/

open Set
open scoped ENNReal
noncomputable section

namespace Curvature.Terminal.ReferenceCrossing

attribute [-instance] Strategy.Selected.intervalCharts Strategy.Selected.intervalManifold

open Initial.Annulus (Parameters)
open LowReference.Selected (BufferNumbers SelectedProduct referenceValue slabValue slabValue_eq
  slabValue_zero)
open Strategy (ReferenceLabel)

universe u

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}
    {P : InputChoices p} {N : BufferNumbers} {D : PreparedInput P} {a : ℝ}

/-- The half bounds `Φ_j(s) ≤ b_j/2`, `j ∈ J_ref`, and `D(s) ≤ d_*/2` at the time s. At zero these
are the instantaneous slice terms, and the integrated terms are zero. -/
structure HalfBounds (R : SelectedProduct.{u} N D a) (M ε d s : ℝ) : Prop where
  values : ∀ j ∈ ReferenceLabel.all, slabValue R.spacePhases s j ≤
    ENNReal.ofReal (ReferenceLabel.bound M ε j / 2)
  distortion : R.distortion s ≤ ENNReal.ofReal (d / 2)

/-- The half bounds of the restriction are those of the product. -/
theorem HalfBounds.restrict_iff {R : SelectedProduct.{u} N D a} {M ε d s r : ℝ} (h₀ : 0 < s)
    (hs : s ≤ a) (hr : r ∈ Icc 0 s) :
    HalfBounds (R.restrict h₀ hs) M ε d r ↔ HalfBounds R M ε d r := by
  refine ⟨fun h => ⟨fun j hj => ?_,?_⟩,fun h => ⟨fun j hj => ?_,?_⟩⟩
  · exact (R.restrict_value h₀ hs hr hj).symm.trans_le (h.values j hj)
  · exact (R.restrict_distortion h₀ hs hr.2).symm.trans_le h.distortion
  · exact (R.restrict_value h₀ hs hr hj).trans_le (h.values j hj)
  · exact (R.restrict_distortion h₀ hs hr.2).trans_le h.distortion

variable (R : SelectedProduct.{u} N D a) (ha : a ≤ 1) {ε M d : ℝ} (hε : ε ∈ Ioc (0:ℝ) 1)
    (h : N.Cbuf * D.d ≤ ε) (hM : 4 ≤ M) (hd : 0 < d)
    (improve : ∀ r (h₀ : 0 < r), r ≤ 1 → ∀ V : SelectedProduct.{u} N D r, V.Provisional M ε d →
      (∀ j ∈ ReferenceLabel.all, referenceValue V.spacePhases h₀ le_rfl j ≤
        ENNReal.ofReal (ReferenceLabel.bound M ε j / 2)) ∧
      V.distortion r ≤ ENNReal.ofReal (d / 2))
include ha hε h hM hd

/-- The half bounds at zero follow from `Y(0) ≤ 1/M ≤ 1/2`, since the outputs vanish there. -/
theorem half_zero : HalfBounds R M ε d 0 := by
  have hM₁ : 1 ≤ M := le_trans (by norm_num) hM
  have hz : (0:ℝ) ∈ Icc 0 a := ⟨le_rfl,R.positive.le⟩
  have h₁ : R.control M ε d 0 ≤ 1/2 := (R.control_zero ha hε h hM₁ hd).trans
    (one_div_le_one_div_of_le two_pos (le_trans (by norm_num) hM))
  obtain ⟨h₂,-⟩ := ((R.control_test ha hε h hM₁ hd).2.2.2 0 hz (1/2) (by norm_num)).mp h₁ 0
    ⟨le_rfl,le_rfl⟩
  refine ⟨fun j hj => ?_,R.distortion_zero.trans_le zero_le⟩
  rcases Finset.mem_union.mp hj with hj | hj
  · exact (h₂ j hj).trans_eq (congrArg ENNReal.ofReal (by ring))
  · exact ((slabValue_zero R.spacePhases).2.2.2.2.2.2.2 j hj).trans_le zero_le

include improve

/-- If `Y(s) ≤ 1`, all half bounds hold on `[0,s]`, and `Y(s) ≤ 1/2`. -/
theorem half_of_control {s : ℝ} (hs : s ∈ Icc 0 a) (hY : R.control M ε d s ≤ 1) :
    (∀ r ∈ Icc 0 s, HalfBounds R M ε d r) ∧ R.control M ε d s ≤ 1/2 := by
  have hM₁ : 1 ≤ M := le_trans (by norm_num) hM
  obtain ⟨-,hm,-,ht⟩ := R.control_test ha hε h hM₁ hd
  have key : ∀ r ∈ Icc 0 s, HalfBounds R M ε d r := fun r hr => by
    rcases hr.1.eq_or_lt with rfl | h₀
    · exact half_zero R ha hε h hM hd
    have hr' : r ≤ a := hr.2.trans hs.2
    obtain ⟨h₁,h₂⟩ := improve r h₀ (hr'.trans ha) (R.restrict h₀ hr')
      ((R.restrict_provisional ha hε h hM₁ hd h₀ hr').mpr ((hm ⟨h₀.le,hr'⟩ hs hr.2).trans hY))
    refine ⟨fun j hj => ?_,(R.restrict_distortion h₀ hr' le_rfl).symm.trans_le h₂⟩
    rw [slabValue_eq _ h₀ hr',← R.restrict_reference h₀ hr' h₀ le_rfl hj]
    exact h₁ j hj
  refine ⟨key,(ht s hs (1/2) (by norm_num)).mpr fun r hr => ⟨fun j hj => ?_,?_⟩⟩
  · exact ((key r hr).values j (Finset.mem_union_left _ hj)).trans_eq
      (congrArg ENNReal.ofReal (by ring))
  · exact (key r hr).distortion.trans_eq (congrArg ENNReal.ofReal (by ring))

/-- The control stays below one. -/
theorem control_lt : R.control M ε d a < 1 := by
  have hM₁ : 1 ≤ M := le_trans (by norm_num) hM
  have h₀ : R.control M ε d 0 < 1 := (R.control_zero ha hε h hM₁ hd).trans_lt
    ((div_lt_one (by linarith)).mpr (by linarith))
  by_contra hn
  obtain ⟨s,hs,hY⟩ := intermediate_value_Icc R.positive.le (R.control_test ha hε h hM₁ hd).1
    ⟨h₀.le,not_lt.mp hn⟩
  linarith [(half_of_control R ha hε h hM hd improve hs hY.le).2]

/-- **Step 2.** Every selected product of length at most one is provisional, with the half bounds
at all times in `[0,a]`. -/
theorem closed_bootstrap : R.Provisional M ε d ∧ ∀ r ∈ Icc 0 a, HalfBounds R M ε d r := by
  have hM₀ : 0 < M := lt_of_lt_of_le (by norm_num) hM
  obtain ⟨hb,-⟩ := half_of_control R ha hε h hM hd improve ⟨R.positive.le,le_rfl⟩
    (control_lt R ha hε h hM hd improve).le
  refine ⟨⟨ha,fun s h₀ hs j hj => ?_,fun s hs => ?_⟩,hb⟩
  · rw [← slabValue_eq _ h₀ hs]
    exact ((hb s ⟨h₀.le,hs⟩).values j (Finset.mem_union_left _ hj)).trans
      (ENNReal.ofReal_le_ofReal (half_le_self (ReferenceLabel.bound_pos hM₀ hε.1 j).le))
  · exact (hb s hs).distortion.trans (ENNReal.ofReal_le_ofReal (half_le_self hd.le))

end Curvature.Terminal.ReferenceCrossing
