import Curvature.Final.Continuation.Estimates
import Curvature.Final.Continuation.Result
import Curvature.Introduction.Assembly.RealTime
import Curvature.Introduction.Propagation.Normal
import Curvature.Measure.Coarea.NullSetting.Smooth

/-!
# Assembly on a closed smooth interval

Proposition `st:a21-main:assembly`. The common preparation gives one time, one low constant and one
sequence of higher constants for the two real bounds, before any datum. On every closed development
of a datum the a priori bounds and the propagation of each intrinsic order hold with these
constants. Reaching the closed low time therefore applies. Its development satisfies the same
estimates on all leaves, including the terminal cap.

The main theorem `Assembly.development` is stated for a given low record and a given higher choice.
The existence of the common preparation (`st:xt-208:preparation-exists`) is the hypothesis of the
corollary `assembly_from`. The interval `[0,b]` carries the charts of a manifold with boundary, with
the inward coordinate `b-s` at the upper end. `Development.closedDiffeomorph` is the product of a
smooth development over `[0,b]` as a diffeomorphism from `[0,b] × Σ` onto the spacetime.
-/

open MeasureTheory Set IsManifold Manifold
open scoped ENNReal ContDiff Manifold Topology
noncomputable section
set_option synthInstance.maxSize 1024

namespace Curvature.Development
open Harmonic (X)
open Temporal (Leaf closedProduct)

local notation "S" => 𝓘(ℝ,X)
local notation "𝓑" => ModelWithCorners.prod (𝓡∂ 1) 𝓘(ℝ,X)

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    [FiniteDimensional ℝ E] {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]
    [T2Space M] [SecondCountableTopology M]
    {D : MaximalData} {J : Time.Forward} {g : BilinearField I M}
    {t : M → ℝ} {ι : D.M → M} {F : ℝ × D.M → M}
    [∀ s : J, ChartedSpace X (Leaf J.toDomain t s)]
    [∀ s : J, IsManifold S ∞ (Leaf J.toDomain t s)]
    (d : Development D I J g t ι F) {b : ℝ} [hb : Fact (0 < b)]

/-- The clock with values in the closed interval, together with the label map. -/
def closedInverse (b : ℝ) [hb : Fact (0 < b)] (p : M) : Icc (0:ℝ) b × D.M :=
  (projIcc 0 b hb.out.le (t p),d.product.label p)

theorem closedInverse_time (hJ : J.carrier = Icc 0 b) (p : M) :
    (d.closedInverse b p).1.val = t p :=
  congrArg Subtype.val (projIcc_of_mem hb.out.le (hJ.le (d.space.slab.values p)))

theorem closedInverse_smooth (hd : d.Smooth) (hJ : J.carrier = Icc 0 b) :
    ContMDiff I 𝓑 ∞ (d.closedInverse b) := by
  refine ContMDiff.prodMk ?_ ((d.smooth_product hd).2.2.2.1 d.product).2
  rw [← contMDiffOn_univ]
  exact contMDiffOn_projIcc.comp (Coarea.scalar_contMDiff hd).contMDiffOn
    fun p _ => hJ.le (d.space.slab.values p)

/-- **The product as a smooth diffeomorphism through both caps.** -/
def closedDiffeomorph (hd : d.Smooth) (hJ : J.carrier = Icc 0 b) :
    (Icc (0:ℝ) b × D.M) ≃ₘ^∞⟮𝓑,I⟯ M where
  toFun := closedProduct b F
  invFun := d.closedInverse b
  left_inv z := by
    have hs : z.1.val ∈ J.carrier := hJ.ge z.1.property
    refine Prod.ext (Subtype.ext ?_) (d.product.label_map ⟨z.1.val,hs⟩ z.2)
    exact (d.closedInverse_time hJ _).trans (d.product.level _ hs z.2)
  right_inv p := by
    have h := congrArg Subtype.val
      (d.product.map_label ⟨t p,d.space.slab.values p⟩ ⟨p,rfl⟩)
    exact (congrArg (fun r => F (r,d.product.label p)) (d.closedInverse_time hJ p)).trans h
  contMDiff_toFun := d.smooth_closedProduct hd hJ
  contMDiff_invFun := d.closedInverse_smooth hd hJ

theorem closedDiffeomorph_apply (hd : d.Smooth) (hJ : J.carrier = Icc 0 b)
    (z : Icc (0:ℝ) b × D.M) : d.closedDiffeomorph hd hJ z = F (z.1.val,z.2) := rfl

theorem closedDiffeomorph_symm_apply (hd : d.Smooth) (hJ : J.carrier = Icc 0 b) (p : M) :
    ((d.closedDiffeomorph hd hJ).symm p).1.val = t p ∧
      ((d.closedDiffeomorph hd hJ).symm p).2 = d.product.label p :=
  ⟨d.closedInverse_time hJ p,rfl⟩

end Curvature.Development

namespace Curvature.Final

open Main (LowRecord HigherChoice)
open Propagation (CutDevelopment)

universe u z a b

/-- The assembly for one datum at a given low record and a given higher choice. -/
theorem Assembly.development {L : LowRecord.{u,0,0,z,a,b}} (H : HigherChoice L)
    (B : BoundedDatum.{u} L.M L.v) :
    ∃ P : CutDevelopment.{u,z} B.data L.T₀,
      SmoothScalar (𝓡∂ 4) (lapse (𝓡∂ 4) P.g P.t) ∧
      Temporal.ProductConclusion (𝓡∂ 4) P.g P.J.toDomain P.t ⟨0,P.J.zero⟩ P.ι P.F ∧
      (∃ E : P.dev.space.EndAtlas univ, IsCompact E.core ∧ E.WeightedContinuous) ∧
      ∀ s : P.J,
        P.dev.H s 0 + P.dev.space.secondDerivativeSize s ≤ ENNReal.ofReal L.C ∧
        ENNReal.ofReal L.C⁻¹ ≤ P.dev.radius s ∧
        ∀ m : ℕ+, P.dev.H s m ≤ ENNReal.ofReal (H.A m) * B.data.P m := by
  have hA (m : ℕ) (hm : 1 ≤ m) : ENNReal.ofReal (H.A m * (B.data.P m).toReal) =
      ENNReal.ofReal (H.A m) * B.data.P m := by
    rw [ENNReal.ofReal_mul (H.positive m hm).le,ENNReal.ofReal_toReal (B.finite m).ne]
  obtain ⟨P,E,hE,hw⟩ := continuation.{u,z} B L.T₀_pos L.C_ge
    (A := fun m => H.A m * (B.data.P m).toReal)
    (fun m hm => mul_nonneg (H.positive m hm).le ENNReal.toReal_nonneg)
    fun d hd ht P s => by
      have h := Closed.low_estimates B.asymptoticallyFlat B.curvature B.volume ⟨hd,ht⟩ P s
      exact ⟨le_self_add.trans h.1,h.2,fun m hm => (Closed.high_estimates B.asymptoticallyFlat
        B.curvature B.volume ⟨hd,ht⟩ P s H hm (B.finite m)).trans (hA m hm).ge⟩
  have hT : L.T₀ ∈ Ioc 0 L.T₀ := ⟨L.T₀_pos,le_rfl⟩
  refine ⟨P,(P.dev.space.clock_normal P.clock).2.1,P.dev.smooth_product P.clock,
    ⟨E,hE,hw⟩,fun s => ?_⟩
  have h := Closed.low_estimates B.asymptoticallyFlat B.curvature B.volume hT P s
  exact ⟨h.1,h.2,fun m => Closed.high_estimates B.asymptoticallyFlat B.curvature B.volume hT P s H
    m.pos (B.finite m)⟩

/-- **Assembly on a closed smooth interval** (`st:a21-main:assembly`), from the existence of the
common preparation. The time `T`, the low constant `C` and the sequence `A` depend only on the two
real bounds and precede the datum. Every datum at `(M,ν)` has a smooth admissible normalized maximal
development over `[0,T]`, with smooth lapse, a product that is a smooth diffeomorphism through both
caps, a weighted continuous end atlas over `[0,T]` with compact core, and the three estimates on
every full leaf. -/
theorem assembly_from (hW : Nonempty Main.Preparation.{u,0,0,z,a,b}) {M ν : ℝ}
    (hM : 0 ≤ M) (hν : 0 < ν) :
    ∃ (T C : ℝ) (A : ℕ+ → ℝ), 0 < T ∧ 0 < C ∧ (∀ m, 0 < A m) ∧
      ∀ B : BoundedDatum.{u} M ν, ∃ P : CutDevelopment.{u,z} B.data T,
        SmoothScalar (𝓡∂ 4) (lapse (𝓡∂ 4) P.g P.t) ∧
        Temporal.ProductConclusion (𝓡∂ 4) P.g P.J.toDomain P.t ⟨0,P.J.zero⟩ P.ι P.F ∧
        (∃ E : P.dev.space.EndAtlas univ, IsCompact E.core ∧ E.WeightedContinuous) ∧
        ∀ s : P.J,
          P.dev.H s 0 + P.dev.space.secondDerivativeSize s ≤ ENNReal.ofReal C ∧
          ENNReal.ofReal C⁻¹ ≤ P.dev.radius s ∧
          ∀ m : ℕ+, P.dev.H s m ≤ ENNReal.ofReal (A m) * B.data.P m := by
  obtain ⟨W⟩ := hW
  let L := W.low hM hν
  let H := L.higher
  exact ⟨L.T₀,L.C,fun m => H.A m,L.T₀_pos,L.C_pos,fun m => H.positive m m.pos,
    fun B => Assembly.development H B⟩

end Curvature.Final
