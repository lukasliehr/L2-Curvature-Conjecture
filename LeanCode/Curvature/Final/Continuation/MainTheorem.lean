import Curvature.Final.Continuation.Geometry
import Curvature.Introduction.Assembly.Extrema
import Curvature.Introduction.Assembly.Uniqueness

/-!
# The bounded `L²` curvature theorem

Theorem `thm:main`. The time `T`, the constant `C` and the sequence `A` depend only on the two real
bounds and are chosen before the datum and the comparisons. The assembly supplies the development,
its end atlas and the three pointwise estimates. The estimates pass to the extrema over `[0,T]`. The
order one is finite on every leaf of the constructed development, and this alone gives the labelled
clock isomorphism with every comparison of the same datum.

The main theorem `bounded_curvature` is stated for a given low record and a given higher choice. The
existence of the common preparation (`st:xt-208:preparation-exists`) is the hypothesis of the
corollary `main_theorem_from`.
-/

open Set
open scoped ENNReal
noncomputable section
set_option synthInstance.maxSize 1024

namespace Curvature.Final

open Introduction.Assembly (observer_extrema)
open Main (LowRecord HigherChoice)

universe u z a b a' b' c

/-- **The bounded `L²` curvature theorem at given common choices**, with `T = L.T₀`, `C = L.C` and
`A = H.A`. -/
theorem bounded_curvature {L : LowRecord.{u,0,0,z,a,b}} (H : HigherChoice L)
    {D : MaximalData.{u}} (h : D.AsymptoticallyFlat) (hp : D.P 0 ≤ ENNReal.ofReal L.M)
    (hv : ENNReal.ofReal L.v ≤ volumeRadius D.metric 1) (hf : ∀ m, D.P m < ⊤) :
    ∃ 𝒟 : SmoothDevelopment.{u,0,0,z} D,
      𝒟.Geometry L.T₀ ∧
      (∃ 𝒜 : 𝒟.dev.space.EndAtlas univ, IsCompact 𝒜.core ∧ 𝒜.WeightedContinuous) ∧
      (⨆ s, (𝒟.N 0 s + 𝒟.derivativeSize s)) ≤ ENNReal.ofReal L.C ∧
      ENNReal.ofReal L.C⁻¹ ≤ (⨅ s, 𝒟.radius s) ∧
      (∀ m : ℕ+, (⨆ s, ∑ j ∈ Finset.range (m+1), 𝒟.N j s) ≤ ENNReal.ofReal (H.A m) * D.P m) ∧
      ∀ 𝒞 : Comparison.{u,a',b',c} D,
        Nonempty ((𝒟.dev.labelled 𝒟.clock).ClockIsomorphism 𝒞.fields) := by
  obtain ⟨e,he⟩ := h
  let B : BoundedDatum.{u} L.M L.v := ⟨D,L.nonnegative,L.positive,e,he,hp,hv,hf⟩
  obtain ⟨P,-,-,hE,hs⟩ := Assembly.development H B
  let 𝒟 : SmoothDevelopment.{u,0,0,z} D := .ofCut P
  have hm (s : 𝒟.J) (m : ℕ+) : 𝒟.dev.H s m ≤ ENNReal.ofReal (H.A m) * D.P m := (hs s).2.2 m
  obtain ⟨-,⟨h₁,-⟩,h₂,h₃⟩ := observer_extrema (C := L.C) (A := fun m => H.A m) hf
    (G := 𝒟.derivativeSize) (V := 𝒟.radius) (N := 𝒟.N)
    (fun s => (𝒟.N_zero s).symm ▸ (hs s).1) (fun s => (hs s).2.1) hm
  refine ⟨𝒟,𝒟.geometry L.T₀_pos P.carrier,hE,h₁,h₂,fun m => (h₃ m).1,fun 𝒞 => ?_⟩
  exact 𝒟.dev.comparison_isomorphism 𝒟.clock 𝒟.admissible 𝒞 fun r hr _ =>
    .inl (.inr ((hm ⟨r,hr.1⟩ 1).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hf 1))))

/-- **Bounded `L²` curvature theorem** (`thm:main`), from the existence of the common preparation.
For real `M ≥ 0` and `ν > 0` there are a time `T > 0`, a constant `C > 0` and positive constants
`A m`, `m ≥ 1`, chosen before the datum. Let `D` be an asymptotically flat maximal vacuum datum with
`P₀ ≤ M`, volume radius at least `ν` and all sizes `P_m` finite. Then `D` has a smooth normalized
maximal development over `[0,T]` with the properties (1)–(5). The carriers of the datum, of the
development and of the comparisons lie in arbitrary universes. -/
theorem main_theorem_from (hW : Nonempty Main.Preparation.{u,0,0,z,a,b}) {M ν : ℝ}
    (hM : 0 ≤ M) (hν : 0 < ν) :
    ∃ (T C : ℝ) (A : ℕ+ → ℝ), 0 < T ∧ 0 < C ∧ (∀ m, 0 < A m) ∧
      ∀ D : MaximalData.{u}, D.AsymptoticallyFlat →
        D.P 0 ≤ ENNReal.ofReal M → ENNReal.ofReal ν ≤ volumeRadius D.metric 1 →
        (∀ m, D.P m < ⊤) →
        ∃ 𝒟 : SmoothDevelopment.{u,0,0,z} D,
          -- (1) existence over `[0,T]`
          𝒟.Geometry T ∧
          -- (2) asymptotic flatness, with one end atlas over `[0,T]` with compact core
          (∃ 𝒜 : 𝒟.dev.space.EndAtlas univ, IsCompact 𝒜.core ∧ 𝒜.WeightedContinuous) ∧
          -- (3) the low bounds
          (⨆ s, (𝒟.N 0 s + 𝒟.derivativeSize s)) ≤ ENNReal.ofReal C ∧
          ENNReal.ofReal C⁻¹ ≤ (⨅ s, 𝒟.radius s) ∧
          -- (4) higher regularity
          (∀ m : ℕ+, (⨆ s, ∑ j ∈ Finset.range (m+1), 𝒟.N j s) ≤
            ENNReal.ofReal (A m) * D.P m) ∧
          -- (5) uniqueness over the common interval
          ∀ 𝒞 : Comparison.{u,a',b',c} D,
            Nonempty ((𝒟.dev.labelled 𝒟.clock).ClockIsomorphism 𝒞.fields) := by
  obtain ⟨W⟩ := hW
  let L := W.low hM hν
  exact ⟨L.T₀,L.C,fun m => L.higher.A m,L.T₀_pos,L.C_pos,fun m => L.higher.positive m m.pos,
    fun D h hp hv hf => bounded_curvature (L := L) L.higher h hp hv hf⟩

end Curvature.Final
