import Curvature.Final.Continuation.Estimates
import Curvature.Final.Continuation.SmoothDevelopment

/-!
# Bounded curvature on a given maximal development

Theorem `thm:given-development`. The time `T`, the constant `C` and the sequence `A` depend only on
the two real bounds and are chosen before the datum, the development and its clock interval `J`.
Every time of `J ∩ [0,T]` lies in a closed cut `[0,b]` of the development with `0 < b ≤ T`. The
estimates on this cut are the asserted ones on the original leaf. No continuation of the
development is used and no extension of `J` is asserted.

The main theorem `given_bounds` is stated for a given low record and a given higher choice. The
existence of the common preparation (`st:xt-208:preparation-exists`) is the hypothesis of the
corollary `given_development_from`.
-/

open Set
open scoped ENNReal
noncomputable section
set_option synthInstance.maxSize 1024

namespace Curvature.Final

open Main (LowRecord HigherChoice)

universe u v w z a b

variable {L : LowRecord.{u,0,0,z,a,b}} (H : HigherChoice L) {D : MaximalData.{u}}
    (h : D.AsymptoticallyFlat) (hp : D.P 0 ≤ ENNReal.ofReal L.M)
    (hv : ENNReal.ofReal L.v ≤ volumeRadius D.metric 1) (𝒟 : SmoothDevelopment.{u,v,w,z} D)

include h hp hv

/-- The estimates at one time of `J ∩ [0,T]`, from a closed cut that contains it. -/
theorem given_pointwise {s : 𝒟.J} (hs : s.val ≤ L.T₀) :
    𝒟.N 0 s + 𝒟.derivativeSize s ≤ ENNReal.ofReal L.C ∧ ENNReal.ofReal L.C⁻¹ ≤ 𝒟.radius s ∧
      ∀ m, 1 ≤ m → D.P m < ⊤ → 𝒟.dev.H s m ≤ ENNReal.ofReal (H.A m) * D.P m := by
  obtain ⟨e,he,h₀⟩ := 𝒟.J.positive
  have hm : 0 < min e L.T₀ := lt_min h₀ L.T₀_pos
  have hb : max s.val (min e L.T₀) ∈ 𝒟.J.carrier := by
    rcases max_choice s.val (min e L.T₀) with hc | hc
    · exact hc.symm ▸ s.property
    · exact hc.symm ▸ 𝒟.J.connected.out 𝒟.J.zero he ⟨hm.le,min_le_left _ _⟩
  have hd : max s.val (min e L.T₀) ∈ Ioc 0 L.T₀ :=
    ⟨lt_max_of_lt_right hm,max_le hs (min_le_right _ _)⟩
  obtain ⟨P,hP⟩ := 𝒟.closed_cut ⟨_,hb⟩ hd.1
  let r : P.J := P.time ⟨𝒟.J.nonneg s.property,le_max_left _ _⟩
  obtain ⟨hH,hk,hr⟩ := hP r s rfl
  have hl := Closed.low_estimates h hp hv hd P r
  rw [hH 0,hk,hr] at hl
  exact ⟨(𝒟.N_zero s).symm ▸ hl.1,hl.2,fun m hm hi =>
    (hH m).symm ▸ Closed.high_estimates h hp hv hd P r H hm hi⟩

/-- **Bounded curvature on a given development, at given common choices.** The estimates hold on
`J ∩ [0,T]` with `T = L.T₀`, `C = L.C` and `A m = (m+1) * H.A m`. -/
theorem given_bounds :
    let I := {s : 𝒟.J | s.val ∈ Icc 0 L.T₀}
    (⨆ s ∈ I, (𝒟.N 0 s + 𝒟.derivativeSize s)) ≤ ENNReal.ofReal L.C ∧
    ENNReal.ofReal L.C⁻¹ ≤ (⨅ s ∈ I, 𝒟.radius s) ∧
    ∀ m : ℕ+, D.P m < ⊤ →
      (⨆ s ∈ I, ∑ j ∈ Finset.range (m+1), 𝒟.N j s) ≤
        ∑ j ∈ Finset.range (m+1), ⨆ s ∈ I, 𝒟.N j s ∧
      ∑ j ∈ Finset.range (m+1), (⨆ s ∈ I, 𝒟.N j s) ≤
        ENNReal.ofReal ((m+1) * H.A m) * D.P m ∧
      ENNReal.ofReal ((m+1) * H.A m) * D.P m < ⊤ := by
  intro I
  refine ⟨iSup₂_le fun s hs => (given_pointwise H h hp hv 𝒟 hs.2).1,
    le_iInf₂ fun s hs => (given_pointwise H h hp hv 𝒟 hs.2).2.1,fun m hi => ⟨?_,?_,
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top hi⟩⟩
  · exact iSup₂_le fun s hs => Finset.sum_le_sum fun j _ =>
      le_iSup₂ (f := fun s (_ : s ∈ I) => 𝒟.N j s) s hs
  · have hj : ∀ j ∈ Finset.range (m+1), (⨆ s ∈ I, 𝒟.N j s) ≤ ENNReal.ofReal (H.A m) * D.P m :=
      fun j hj => iSup₂_le fun s hs => (𝒟.dev.space.observerSize_le_H s
        (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))).trans
          ((given_pointwise H h hp hv 𝒟 hs.2).2.2 m m.pos hi)
    refine (Finset.sum_le_card_nsmul _ _ _ hj).trans_eq ?_
    rw [Finset.card_range,nsmul_eq_mul,← mul_assoc,ENNReal.ofReal_mul (by positivity)]
    congr 2
    rw [← Nat.cast_succ,ENNReal.ofReal_natCast]

omit h hp hv in
/-- **Bounded curvature on a given maximal development** (`thm:given-development`), from the
existence of the common preparation. For real `M ≥ 0` and `ν > 0` there are a time `T > 0`, a
constant `C ≥ 1` and positive constants `A m`, `m ≥ 1`, chosen before the datum, the development and
the time interval. Let `D` be an asymptotically flat maximal vacuum datum with `P₀ ≤ M` and volume
radius at least `ν`, and let `𝒟` be any smooth admissible normalized maximal development of `D` over
a forward interval `J`. Then the low bounds hold on `J ∩ [0,T]`, and the bound of order `m` holds
there as soon as `P_m` is finite. -/
theorem given_development_from (hW : Nonempty Main.Preparation.{u,0,0,z,a,b}) {M ν : ℝ}
    (hM : 0 ≤ M) (hν : 0 < ν) :
    ∃ (T C : ℝ) (A : ℕ+ → ℝ), 0 < T ∧ 1 ≤ C ∧ (∀ m, 0 < A m) ∧
      ∀ D : MaximalData.{u}, D.AsymptoticallyFlat →
        D.P 0 ≤ ENNReal.ofReal M → ENNReal.ofReal ν ≤ volumeRadius D.metric 1 →
        ∀ 𝒟 : SmoothDevelopment.{u,v,w,z} D,
          let I := {s : 𝒟.J | s.val ∈ Icc 0 T}
          -- (1) the low bounds on `J ∩ [0,T]`
          (⨆ s ∈ I, (𝒟.N 0 s + 𝒟.derivativeSize s)) ≤ ENNReal.ofReal C ∧
          ENNReal.ofReal C⁻¹ ≤ (⨅ s ∈ I, 𝒟.radius s) ∧
          -- (2) every positive order with a finite initial size
          ∀ m : ℕ+, D.P m < ⊤ →
            (⨆ s ∈ I, ∑ j ∈ Finset.range (m+1), 𝒟.N j s) ≤
              ∑ j ∈ Finset.range (m+1), ⨆ s ∈ I, 𝒟.N j s ∧
            ∑ j ∈ Finset.range (m+1), (⨆ s ∈ I, 𝒟.N j s) ≤ ENNReal.ofReal (A m) * D.P m ∧
            ENNReal.ofReal (A m) * D.P m < ⊤ := by
  obtain ⟨W⟩ := hW
  let L := W.low hM hν
  exact ⟨L.T₀,L.C,fun m => (m+1) * L.higher.A m,L.T₀_pos,L.C_ge,
    fun m => mul_pos (by positivity) (L.higher.positive m m.pos),
    fun D h hp hv 𝒟 => given_bounds (L := L) L.higher h hp hv 𝒟⟩

end Curvature.Final
