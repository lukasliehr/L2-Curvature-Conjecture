import Curvature.Optical.FixedFace.Traces.Planar
import Curvature.Sharp.Setting.Mixed
import Curvature.Sharp.Setting.Slices.Basic
import Curvature.Sobolev.OrderZero

/-!
# Scalar primitive data on a cylinder

The functions `W`, `G` and `E` of `st:fd109-3:lapse-traces` and
`st:a19-ordinary-incoming:estimates`. A function on the cylinder with values
in `H^r` has a strongly measurable path of real Sobolev classes whose
physical representatives are its sections. Both norms of `W` therefore
refer to one function. The two equations hold against tests on the open cylinder.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal Topology Real ContDiff Distributions
noncomputable section

namespace Curvature.Optical.FixedFace.Traces

open Sharp (X time slab openSlab tx)
open Sharp.PlaneSobolev (half_range)
open Sobolev (Hs HasWeakDeriv)
open RaySup (Base)

/-- A function on the cylinder whose sections form a measurable path in `H^r`. Its size
in `L²_t H^r_y` is `eLpNorm U 2 (time s)`. -/
structure Sections {r : ℝ} (hr : 0 ≤ r) (s : ℝ) (w : Base → ℝ)
    (U : ℝ → Hs.realSpace r 2 ℝ) : Prop where
  path : AEStronglyMeasurable U (time s)
  joint : AEStronglyMeasurable w (slab s)
  ae : ∀ᵐ t ∂time s, ⇑(Hs.realPhysical hr (U t)) =ᵐ[volume] fun x => w (t,x)

namespace Sections

variable {r s : ℝ} {hr : 0 ≤ r} {w : Base → ℝ} {U : ℝ → Hs.realSpace r 2 ℝ}
    (h : Sections hr s w U)
include h

/-- Integrate an embedding of the sections in time. -/
theorem embed (p : ℝ≥0∞) {C : ℝ≥0∞} (q : ℝ≥0∞)
    (hC : ∀ f : Hs.realSpace r 2 ℝ, eLpNorm ⇑(Hs.realPhysical hr f) p volume ≤ C * ‖f‖ₑ) :
    tx s q p w ≤ C * eLpNorm U q (time s) := by
  refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' q h.path ?_
  filter_upwards [h.ae] with t ht
  rw [enorm_eq_self,← eLpNorm_congr_ae ht]
  exact hC _

theorem two : eLpNorm w 2 (slab s) ≤ eLpNorm U 2 (time s) := by
  rw [← Sharp.tx_two h.joint]
  refine (h.embed 2 (C := 1) 2 fun f => ?_).trans_eq (one_mul _)
  rw [one_mul,← Lp.enorm_def,← ofReal_norm,← ofReal_norm,Hs.realPhysical_norm]
  exact ENNReal.ofReal_le_ofReal (Hs.physical_norm_le hr f.val)

theorem mem (hf : eLpNorm U 2 (time s) < ⊤) : MemLp w 2 (slab s) :=
  ⟨h.joint,h.two.trans_lt hf⟩

end Sections

theorem Sections.eight {s : ℝ} {w : Base → ℝ} {U : ℝ → Hs.realSpace 1 2 ℝ}
    (h : Sections zero_le_one s w U) :
    tx s 2 8 w ≤ ENNReal.ofReal (4*√8) * eLpNorm U 2 (time s) :=
  h.embed 8 2 fun f => by
    simpa only [ENNReal.ofReal_ofNat] using
      Sharp.PlaneSobolev.real_order_one (r := 8) (by norm_num) f

theorem Sections.four {s : ℝ} {w : Base → ℝ} {U : ℝ → Hs.realSpace (1/2) 2 ℝ}
    (h : Sections half_range.1.le s w U) :
    tx s 2 4 w ≤ ENNReal.ofReal (Sharp.PlaneSobolev.C (1/2)) * eLpNorm U 2 (time s) :=
  h.embed 4 2 Sharp.PlaneSobolev.real_four

/-- The data `∂_t W = G` and `h = G + E` in distributions on the open cylinder, with
`W` in `L²_t H¹_y ∩ L^∞_t L⁴_y`, `G` in `L²` and `E` in `L²_t H^{1/2}_y`. The four sizes
are collected in `Primitive.size`. -/
structure Primitive (s : ℝ) (h : Base → ℝ) where
  W : Base → ℝ
  path : ℝ → Hs.realSpace 1 2 ℝ
  sections : Sections zero_le_one s W path
  G : Base → ℝ
  measurable : AEStronglyMeasurable G (slab s)
  E : Base → ℝ
  error : ℝ → Hs.realSpace (1/2) 2 ℝ
  half : Sections half_range.1.le s E error
  transport : HasWeakDeriv volume (openSlab s) [(1,0)] W G
  split : ∀ φ : 𝓓(openSlab s,ℝ), ∫ z, φ z • h z = ∫ z, φ z • (G z + E z)

namespace Primitive

variable {s : ℝ} {h : Base → ℝ} (D : Primitive s h)

/-- The sum of the norms of `W`, `G` and `E`. -/
def size : ℝ≥0∞ :=
  eLpNorm D.path 2 (time s) + eLpNorm D.G 2 (slab s) + tx s ⊤ 4 D.W + eLpNorm D.error 2 (time s)

theorem finite (hD : D.size < ⊤) : eLpNorm D.path 2 (time s) < ⊤ ∧ eLpNorm D.G 2 (slab s) < ⊤ ∧
    tx s ⊤ 4 D.W < ⊤ ∧ eLpNorm D.error 2 (time s) < ⊤ := by
  simp only [size,ENNReal.add_lt_top] at hD
  exact ⟨hD.1.1.1,hD.1.1.2,hD.1.2,hD.2⟩

/-- For a locally integrable source the splitting holds almost everywhere. -/
theorem split_ae (hh : LocallyIntegrableOn h (openSlab s) volume) (hG : MemLp D.G 2 (slab s))
    (hE : MemLp D.E 2 (slab s)) : ∀ᵐ z ∂slab s, h z = D.G z + D.E z := by
  have hl {f : Base → ℝ} (hf : MemLp f 2 (slab s)) : LocallyIntegrableOn f (openSlab s) volume := by
    rw [Sharp.slab_open] at hf
    exact locallyIntegrableOn_of_locallyIntegrable_restrict (hf.locallyIntegrable one_le_two)
  have hs := hl (hG.add hE)
  have he := Sobolev.test_separation (μ := volume) (Ω := openSlab s) (f := h - (D.G + D.E))
    (hh.sub hs) fun φ => by
      have hi := Sobolev.integrable_test_smul hh φ
      have hj := Sobolev.integrable_test_smul hs φ
      rw [Sobolev.test_integral_eq]
      simp only [Pi.sub_apply,smul_sub]
      rw [integral_sub hi hj]
      exact sub_eq_zero.mpr (D.split φ)
  rw [Sharp.slab_open]
  exact he.mono fun z hz => sub_eq_zero.mp hz

end Primitive
end Curvature.Optical.FixedFace.Traces
