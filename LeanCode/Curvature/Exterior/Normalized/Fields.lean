import Curvature.Exterior.Normalized.Momentum

/-!
# Components of the normalized fields

Lemma 70.32 (`st:fd094-2:normalized-jets`). The flat comparison
uses both an identity metric and affine momentum, whereas the affine
normal keeps the actual metric. Only the momentum changes in the
second comparison.
-/

open Filter Set
open scoped Matrix.Norms.Frobenius ContDiff Real RealInnerProductSpace
noncomputable section

namespace Curvature.Exterior.Normalized

open Angular (Space ChartPlane)
open Einstein (Mat)
open RoundJets (W Index omega U)
open Optical.PositiveMaps (Output)
open Optical.JetProducts (jet)

set_option synthInstance.maxSize 3072

variable {Λ R R₀ S s L ε : ℝ} {d : ScaledPhase Λ R R₀ S} {c : Index} {m : ℕ} {w : W}

def G (d : ScaledPhase Λ R R₀ S) (s : ℝ) (w : W) := d.G s w.fst

def b (d : ScaledPhase Λ R R₀ S) (c : Index) (s : ℝ) (w : W) :=
  Star.β (G d s w) (P d c s w)

def N (d : ScaledPhase Λ R R₀ S) (c : Index) (s : ℝ) (w : W) :=
  Star.N (G d s w) (P d c s w)

def NStar (d : ScaledPhase Λ R R₀ S) (c : Index) (s : ℝ) (w : W) :=
  Star.NStar (G d s w) (omega c w.snd)

theorem smooth_G (hs : s ∈ d.J) : ContDiff ℝ ∞ (G d s) :=
  (d.smooth_G.spatial hs).comp (WithLp.fstL 2 ℝ Space ChartPlane).contDiff

theorem metric_jets (hs : s ∈ d.J) (hl : 1 ≤ L) (he : ε ∈ Icc (0:ℝ) 1)
    (hj : jet m (fun y => d.h s y - 1) w.fst ≤ L * ε) :
    jet m (G d s) w ≤ InverseJets.C 3 Λ (L^2) m ∧
    jet m (G d s - identity) w ≤ PhaseInverse.C m Λ L * ε := by
  let X := WithLp.fstL 2 ℝ Space ChartPlane
  have hh : ContDiff ℝ ∞ (d.h s) := d.smooth_h.spatial hs
  have hg : ContDiff ℝ ∞ (d.G s) := d.smooth_G.spatial hs
  have h' := hh.contDiffOn (s := univ)
  have hc := d.h_bounds hs w.fst
  have hsym := d.h_symmetric hs w.fst
  have hp := zero_lt_one.trans_le hl
  have he' := he.2.trans hl
  refine ⟨(SymbolJets.pre X (WithLp.norm_fst_le _) hg m w).trans ?_,
    (SymbolJets.pre X (WithLp.norm_fst_le _) (hg.sub (contDiff_const (c := 1))) m w).trans ?_⟩
  · exact PhaseInverse.inverse_jet isOpen_univ h' (mem_univ w.fst) hsym hc d.ellipticity hp he' hj
  · exact PhaseInverse.defect isOpen_univ h' (mem_univ w.fst) hsym hc d.ellipticity hp he' hj

theorem second {f : W → Output} (hf : ContDiffAt ℝ ∞ f w) (m : ℕ) :
    jet m (fun u => (f u).fst.snd) w ≤ jet m f w := by
  let L := WithLp.fstL 2 ℝ (WithLp 2 (ℝ × ℝ)) (WithLp 2 (Space × ℝ))
  exact (SymbolJets.snd (L.contDiff.contDiffAt.comp w hf) m).trans (SymbolJets.fst hf m)

theorem third {f : W → Output} (hf : ContDiffAt ℝ ∞ f w) (m : ℕ) :
    jet m (fun u => (f u).snd.fst) w ≤ jet m f w := by
  let L := WithLp.sndL 2 ℝ (WithLp 2 (ℝ × ℝ)) (WithLp 2 (Space × ℝ))
  exact (SymbolJets.fst (L.contDiff.contDiffAt.comp w hf) m).trans (SymbolJets.snd hf m)

theorem actual_fields (hs : s ∈ d.J) (c : Index) (w : W) :
    (fields (G d s) (P d c s) w).fst.snd = b d c s w ∧
    (fields (G d s) (P d c s) w).snd.fst = N d c s w ∧
    (fields (G d s) (P d c s) w).snd.snd = (b d c s w)⁻¹ := by
  rw [fields, Function.comp_apply, input,
    SymbolJets.output (G := G d s) (x := w) (d.h_symmetric hs w.fst).inv]
  exact ⟨rfl,rfl,(inv_inv _).symm⟩

theorem affine_field (hs : s ∈ d.J) (c : Index) (w : W) :
    (fields (G d s) (Ω c) w).snd.fst = NStar d c s w := by
  rw [fields, Function.comp_apply, input,
    SymbolJets.output (G := G d s) (x := w) (d.h_symmetric hs w.fst).inv]
  rfl

theorem flat_fields (c : Index) (w : W) :
    (fields identity (Ω c) w).fst.snd = 1 ∧
    (fields identity (Ω c) w).snd.fst = -Ω c w := by
  rw [fields, Function.comp_apply, input, SymbolJets.output (G := identity) Matrix.isSymm_one]
  change Star.β 1 (Ω c w) = 1 ∧ Star.N 1 (Ω c w) = -Ω c w
  simp [Star.N,Star.β,Star.μ,euclideanOperator_one,unit]

theorem uniform (hs : s ∈ d.J) (h : ContDiffAt ℝ ∞ (fields (G d s) (P d c s)) w) (m : ℕ) :
    jet m (N d c s) w + jet m (fun v => (b d c s v)⁻¹) w ≤
      2 * jet m (fields (G d s) (P d c s)) w := by
  have hn := third h m
  have hb := fourth h m
  simp only [fun v => (actual_fields hs c v).2.1] at hn
  simp only [fun v => (actual_fields hs c v).2.2] at hb
  rw [two_mul]
  exact add_le_add hn hb

theorem defects (hs : s ∈ d.J) (h : ContDiffAt ℝ ∞ (fields (G d s) (P d c s)) w)
    (h₀ : ContDiffAt ℝ ∞ (fields identity (Ω c)) w) (m : ℕ) :
    jet m (fun v => b d c s v - 1) w + jet m (N d c s + Ω c) w ≤
      2 * jet m (fields (G d s) (P d c s) - fields identity (Ω c)) w := by
  have hb := second (h.sub h₀) m
  have hn := third (h.sub h₀) m
  simp only [WithLp.sub_fst,WithLp.sub_snd,fun v => (actual_fields hs c v).1,
    fun v => (flat_fields c v).1] at hb
  simp only [WithLp.sub_fst,WithLp.sub_snd,fun v => (actual_fields hs c v).2.1,
    fun v => (flat_fields c v).2,sub_neg_eq_add] at hn
  rw [two_mul]
  exact add_le_add hb hn

theorem affine_defect (hs : s ∈ d.J) (h : ContDiffAt ℝ ∞ (fields (G d s) (P d c s)) w)
    (ha : ContDiffAt ℝ ∞ (fields (G d s) (Ω c)) w) (m : ℕ) :
    jet m (N d c s - NStar d c s) w ≤
      jet m (fields (G d s) (P d c s) - fields (G d s) (Ω c)) w := by
  have hn := third (h.sub ha) m
  simp only [WithLp.sub_fst,WithLp.sub_snd,fun v => (actual_fields hs c v).2.1,
    affine_field hs c] at hn
  exact hn

end Curvature.Exterior.Normalized
