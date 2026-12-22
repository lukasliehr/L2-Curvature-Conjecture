import Curvature.Exterior.ScaledPhase.Germs

/-!
# Smooth extensions of the scaled symbol and its gradients

The Hamiltonian of `st:fd094-2:scaled-phase` is smooth as long as
the momentum is nonzero. The extension used for its spatial partials
is evaluated at the same time face as the Hamiltonian. This gives
the regularity at the start of `st:fd094-2:physical-rays`.
-/

open Filter Set
open scoped ContDiff Topology Real RealInnerProductSpace Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Exterior.ScaledPhase

open Angular (Space)
open Einstein (Mat)
open Optical.Slab (Germ side)

variable {Λ R R₀ S s : ℝ} (d : ScaledPhase Λ R R₀ S)

theorem H_germ (hs : s ∈ d.J) (Y : Space) {P : Space} (hP : P ≠ 0) :
    Germ d.J (fun z : ℝ × Space × Space => d.H z.1 z.2.1 z.2.2) (s,Y,P) := by
  let proj := fun z : ℝ × Space × Space => (z.1,z.2.1)
  have hp : ContDiff ℝ ∞ proj := contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)
  have hm : MapsTo proj (side d.J (Space × Space)) (side d.J Space) :=
    fun _ hz => ⟨hz.1,mem_univ _⟩
  have hz : (s,Y,P) ∈ side d.J (Space × Space) := ⟨hs,mem_univ _⟩
  have ha := reindex (x := (s,Y,P)) hp hm (d.smooth_a _ (hm hz))
  have hG := reindex (x := (s,Y,P)) hp hm (d.smooth_G _ (hm hz))
  have hpr : Germ d.J (fun z : ℝ × Space × Space => z.2.2) (s,Y,P) :=
    ⟨univ,_,isOpen_univ,mem_univ _,(contDiff_snd.comp contDiff_snd).contDiffOn,.rfl⟩
  have hu : ContDiff ℝ ∞ (fun z : Mat 3 × Space => Star.μ z.1 z.2) :=
    contDiff_snd.inner ℝ ((Optical.PositiveMaps.operator.contDiff.comp contDiff_fst).clm_apply
      contDiff_snd)
  have hμ := (germ_pair hG hpr).postcomp hz isOpen_univ (mem_univ _) hu.contDiffOn
  have hq := hμ.postcomp (a := Real.sqrt) hz isOpen_Ioi (d.μ_pos hs Y hP)
    (contDiffOn_id.sqrt fun _ h => (show (0:ℝ) < _ from h).ne')
  exact (germ_pair ha hq).postcomp (a := fun z : ℝ × ℝ => z.1 * z.2) hz isOpen_univ
    (mem_univ _) (contDiff_fst.mul contDiff_snd).contDiffOn

theorem W_germ (hs : s ∈ d.J) (Y : Space) {P : Space} (hP : P ≠ 0) :
    Germ d.J (fun z : ℝ × Space × Space => d.W z.1 z.2.1 z.2.2) (s,Y,P) :=
  germ_gradient (d.H_germ hs Y hP)

theorem V_germ (hs : s ∈ d.J) (Y : Space) {P : Space} (hP : P ≠ 0) :
    Germ d.J (fun z : ℝ × Space × Space => d.V z.1 z.2.1 z.2.2) (s,Y,P) := by
  let σ := fun z : ℝ × Space × Space => (z.1,z.2.2,z.2.1)
  have hσ : ContDiff ℝ ∞ σ := by unfold σ; fun_prop
  have hm : MapsTo σ (side d.J (Space × Space)) (side d.J (Space × Space)) :=
    fun _ hz => ⟨hz.1,mem_univ _⟩
  have h := reindex (x := (s,P,Y)) hσ hm (d.H_germ hs Y hP)
  have hg := reindex (x := (s,Y,P)) hσ hm (germ_gradient h)
  exact hg.postcomp (a := fun v : Space => -v) ⟨hs,mem_univ _⟩ isOpen_univ (mem_univ _)
    contDiff_id.neg.contDiffOn

private theorem to_pair {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {I : Set ℝ} {f : ℝ × Space × Space → E} {z : Pair}
    (h : Germ I f (s,z.fst,z.snd)) :
    Germ I (fun p : ℝ × Pair => f (p.1,p.2.fst,p.2.snd)) (s,z) :=
  reindex (a := fun p : ℝ × Pair => (p.1,p.2.fst,p.2.snd))
    (contDiff_fst.prodMk ((WithLp.prodContinuousLinearEquiv 2 ℝ Space Space).contDiff.comp
      contDiff_snd)) (fun _ hz => ⟨hz.1,mem_univ _⟩) h

theorem symbols (hs : s ∈ d.J) {z : Pair} (hz : z.snd ≠ 0) :
    Germ d.J (fun p : ℝ × Pair => d.symbol p.1 p.2) (s,z) ∧
    Germ d.J (fun p : ℝ × Pair => d.velocity p.1 p.2) (s,z) ∧
    Germ d.J (fun p : ℝ × Pair => d.force p.1 p.2) (s,z) :=
  ⟨to_pair (d.H_germ hs z.fst hz),to_pair (d.V_germ hs z.fst hz),
    to_pair (d.W_germ hs z.fst hz)⟩

theorem symbols_smooth (hs : s ∈ d.J) {z : Pair} (hz : z.snd ≠ 0) :
    ContDiffAt ℝ ∞ (d.symbol s) z ∧ ContDiffAt ℝ ∞ (d.velocity s) z ∧
      ContDiffAt ℝ ∞ (d.force s) z := by
  obtain ⟨h₁,h₂,h₃⟩ := d.symbols hs hz
  exact ⟨germ_spatial hs h₁,germ_spatial hs h₂,germ_spatial hs h₃⟩

end Curvature.Exterior.ScaledPhase
