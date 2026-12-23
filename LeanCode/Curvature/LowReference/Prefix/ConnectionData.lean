import Curvature.LowReference.Prefix.ScreensConnection
import Curvature.Optical.Lapse.Potential.RemainderPointwise
import Curvature.ProductSlab.Sources.Reference
import Curvature.Strategy.PrefixInputs.Bounds

/-!
# The connection of a normal record in the reference arrays

For `st:fd180-2:connection`. The normal record contains the reference data of
`st:fd158-1:reference-data` at the constant `K₀` of the low choices, with the numbers M, ε and `d_*`
of the record. The quantities `Φ₁`, `Φ₃` and `Φ₄` at the final time are the mixed norms of the
arrays in the original labels. The initial inequality (S5) bounds `A(0)`, and the curl identity
`A = curl B + E₀` bounds `dA` on every leaf.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ContDiff ENNReal Manifold Topology
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.NormalRecord.Record

open Bel (ChartPoint)
open DivCurl (arrayNorm arrayNorm_add)
open Initial.Annulus (Parameters)
open Optical.Lapse
open Optical.Lapse.Framed (len len_nonneg)
open Strategy (Label Pair)

universe u

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}
  {L : Low p} {μ : Multipliers L} {ε : ℝ} (N : Record.{u} μ ε)

/-! ### The tried quantities in the labels -/

/-- `Φ₁(S) = ‖𝐑‖_{L^∞_tL²}` -/
theorem curvature_quantity : N.datum.R.Φ N.length.1 le_rfl (some .b1) =
    N.datum.framed.mixed ⊤ 2 N.datum.framed.R :=
  (N.datum.R.S.Φ_b1 (𝒯 := N.datum.R.phases.fixed) N.length.1 le_rfl).trans
    (N.datum.R.S.framed_norms N.datum.R.label ⊤ 2).1.symm

/-- `Φ₃(S) = ‖A‖_{L^∞_tL²} + ‖(TA,dA)‖_{L^∞_tL²}` -/
theorem spatial_quantity : N.datum.R.Φ N.length.1 le_rfl (some .b3) =
    N.datum.framed.mixed ⊤ 2 N.datum.framed.pairs +
      N.datum.framed.mixed ⊤ 2 (N.datum.framed.full N.datum.framed.pairs) := by
  have h := N.datum.R.S.framed_norms N.datum.R.label ⊤ 2
  exact (N.datum.R.S.Φ_b3 (𝒯 := N.datum.R.phases.fixed) N.length.1 le_rfl).trans
    (congrArg₂ (· + ·) h.2.1.symm h.2.2.1.symm)

/-- The seven norms of `A₀` in `Φ₄(S)`. -/
theorem temporal_quantity : let B := N.datum.framed
    N.datum.R.Φ N.length.1 le_rfl (some .b4) =
      B.mixed ⊤ 4 B.pairs₀ + B.mixed ⊤ 2 (B.d B.pairs₀) + B.mixed 2 ⊤ B.pairs₀ +
        B.mixed ⊤ 3 (B.d B.pairs₀) + B.mixed ⊤ (3/2) (B.d (B.d B.pairs₀)) +
        B.mixed 2 pE B.Y + B.mixed 2 sE (B.d B.Y) := by
  intro B
  let S := N.datum.R.S
  let Ψ := N.datum.R.label
  have h := S.Φ_b4 (𝒯 := N.datum.R.phases.fixed) N.length.1 le_rfl
  rw [← (S.framed_norms Ψ ⊤ 4).2.2.2.2.1,← (S.framed_norms Ψ ⊤ 2).2.2.2.2.2,
    ← (S.framed_norms Ψ 2 ⊤).2.2.2.2.1,← (S.framed_norms Ψ ⊤ 3).2.2.2.2.2,
    ← S.framed_temporal_second Ψ ⊤ (3/2),← S.framed_temporal_time Ψ 2 (42/13),
    ← S.framed_temporal_mixed Ψ 2 (14/9)] at h
  exact h

/-! ### The reference data -/

/-- The bound (B11) in the labels, `‖A‖_{L²_tL⁷} ≤ Mm`. -/
theorem pairs_seven : N.datum.framed.mixed 2 7 N.datum.framed.pairs ≤
    ENNReal.ofReal (μ.M*(μ.M*ε)) := by
  refine (N.datum.R.S.framed_norms N.datum.R.label 2 7).2.1.trans_le ?_
  refine (N.datum.R.S.Φ_b11 (𝒯 := N.datum.R.phases.fixed) N.length.1 le_rfl).ge.trans ?_
  refine (N.bootstrap N.length.1 le_rfl (some .b11) (by decide)).trans_eq (congrArg _ ?_)
  change μ.M^2*ε = _
  ring

/-- The terms of (B4) which are used in the temporal theorem. -/
theorem temporal_sizes : let B := N.datum.framed
    B.mixed ⊤ 4 B.pairs₀ + B.mixed ⊤ 2 (B.d B.pairs₀) + B.mixed 2 pE B.Y +
      B.mixed 2 sE (B.d B.Y) ≤ ENNReal.ofReal (μ.M*ε) := by
  intro B
  refine le_trans ?_ (N.temporal_quantity.ge.trans
    (N.bootstrap N.length.1 le_rfl (some .b4) (by decide)))
  exact add_le_add (add_le_add (le_self_add.trans (le_self_add.trans le_self_add)) le_rfl) le_rfl

/-- **Definition** `st:fd158-1:reference-data` for the record, at the constant `K₀` of the low
choices. The product, the frame and the arrays are those of the record. -/
def referenceData : ReferenceData L.K₀ N.S μ.M ε μ.d where
  toFramed := N.datum.framed
  time := N.length.2
  vacuum := N.datum.normalData.vacuum
  maximal := N.datum.normalData.maximal
  coulomb := N.datum.normalData.coulomb
  one_le_M := μ.one_le_M
  eps := N.scale
  nonneg := μ.range.1.le
  limit := N.datum.lapse_limit
  path := by
    obtain ⟨w,hw,hv,-⟩ := N.outputs.path
    exact ⟨w,hw,hv⟩
  initial := N.initial
  time_integral := N.datum.shear
  curvature := N.datum.normalData.curvature
  spatial := N.connection.spatial
  seven := N.pairs_seven
  temporal := N.temporal_sizes

/-! ### The initial leaf and the curl identity -/

/-- The bound of `A(0)` in the initial inequality (S5). -/
theorem initial_pairs :
    N.datum.framed.leafSize 0 2 N.datum.framed.pairs ≤ ENNReal.ofReal (L.CI*ε) := by
  obtain ⟨s,hs,B,b₁,b₂,h⟩ := N.datum.R.small.initial
  let S := N.datum.R.S
  have h₁ := S.framed_leafSize N.datum.R.label (U := S.A) (V := N.datum.framed.pairs)
    (fun a z hz => S.framed_conn N.datum.R.label hz _ _ _) 2 S.zero
  refine (show N.datum.framed.leafSize 0 2 N.datum.framed.pairs = _ from h₁).trans_le ?_
  exact (le_self_add.trans (le_self_add.trans (le_self_add.trans le_self_add))).trans h.bound

/-- The frame derivatives of `A = curl B + E₀` on a leaf. -/
theorem gradient_leaf {t : ℝ} (ht : t ∈ Icc 0 N.S) : let B := N.datum.framed
    B.leafSize t 2 (B.d B.pairs) ≤ B.leafSize t 2 (B.d N.remainder) +
      ENNReal.ofReal √2 * B.leafSize t 2 (B.d (B.d N.potentials)) := by
  intro B
  have hU := B.d_smooth N.potential_labels
  have hd : BorelArray N.S (B.d N.remainder) :=
    .of_continuous fun i => (B.d_smooth N.remainder_smooth i).continuousOn
  have hc : BorelArray N.S (B.d (curlArray (B.d N.potentials))) :=
    .of_continuous fun i => (B.d_smooth (curlArray_smooth hU) i).continuousOn
  have he {z : ChartPoint} (hz : z ∈ slab N.S) : len (B.d B.pairs) z ≤
      len (B.d N.remainder) z + len (B.d (curlArray (B.d N.potentials))) z := by
    refine le_of_eq_of_le (congrArg arrayNorm (funext fun a => ?_)) (arrayNorm_add
      (fun a => B.d N.remainder a z) fun a => B.d (curlArray (B.d N.potentials)) a z)
    have h := B.ds_add (N.remainder_smooth a.2) (curlArray_smooth hU a.2) hz a.1
    refine Eq.trans (B.ds_congr hz (fun y _ => ?_) a.1) h
    exact (sub_add_cancel (B.pairs a.2 y) (curlArray (B.d N.potentials) a.2 y)).symm
  refine (eLpNorm_mono_real (g := fun x => len (B.d N.remainder) (t,x) +
    len (B.d (curlArray (B.d N.potentials))) (t,x)) fun x => ?_).trans
      ((eLpNorm_add_le (hd.slice ht).aestronglyMeasurable (hc.slice ht).aestronglyMeasurable
        one_le_two).trans (add_le_add le_rfl ?_))
  · exact (Real.norm_of_nonneg (Real.sqrt_nonneg _)).trans_le (he ⟨ht,mem_univ x⟩)
  · exact Fields.leafSize_scale ht (Real.sqrt_nonneg 2) fun z hz => B.curl_gradient hU hz

end Curvature.NormalRecord.Record
