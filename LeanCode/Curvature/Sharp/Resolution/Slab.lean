import Curvature.Sharp.Resolution.Bands
import Curvature.Fourier.ProductL2.Slice

/-!
# Localization for measurable slab representatives

Definition 23.6(3). The frequency support requirement is a
condition on almost every time slice, independent of the chosen
jointly measurable representative. No time integrability is
required by localization.
-/

open Filter MeasureTheory Metric Set FourierTransform
open scoped ENNReal ContDiff Topology Real ComplexConjugate
noncomputable section

namespace Curvature.Sharp

open Sobolev (L2Class Hs weight weight_pos)

open Fourier.ProductL2 (slice slice_of_ae coe_slice)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {T : ℝ} {N j : ℕ} {u v : ℝ × X → E}

def SlabLocalized (T : ℝ) (N j : ℕ) (u : ℝ × X → E) : Prop :=
  AEStronglyMeasurable u (slab T) ∧
  ∀ᵐ t ∂time T, ∃ f : L2Class 2 E, (f : X → E) =ᵐ[volume] (fun x => u (t,x)) ∧ Localized N j f

theorem SlabLocalized.slice (h : SlabLocalized T N j u) :
    ∀ᵐ t ∂time T, MemLp (fun x => u (t,x)) 2 volume ∧
      Localized N j (Fourier.ProductL2.slice volume u t) := by
  filter_upwards [h.2] with t ht
  obtain ⟨f,hf,hl⟩ := ht
  rw [slice_of_ae hf.symm]
  exact ⟨(Lp.memLp f).ae_eq hf,hl⟩

theorem slabLocalized_iff : SlabLocalized T N j u ↔ AEStronglyMeasurable u (slab T) ∧
    ∀ᵐ t ∂time T, MemLp (fun x => u (t,x)) 2 volume ∧ Localized N j (slice volume u t) := by
  refine ⟨fun h => ⟨h.1,h.slice⟩,fun h => ⟨h.1,?_⟩⟩
  filter_upwards [h.2] with t ht using ⟨slice volume u t,coe_slice ht.1,ht.2⟩

theorem SlabLocalized.congr (h : SlabLocalized T N j u) (he : u =ᵐ[slab T] v) :
    SlabLocalized T N j v := by
  refine ⟨h.1.congr he,?_⟩
  filter_upwards [h.2,Measure.ae_ae_of_ae_prod he] with t ht he'
  obtain ⟨f,hf,hl⟩ := ht
  exact ⟨f,hf.trans he',hl⟩

theorem SlabLocalized.mono {M : ℕ} (h : SlabLocalized T N j u) (hn : N ≤ M) :
    SlabLocalized T M j u := by
  refine ⟨h.1,?_⟩
  filter_upwards [h.2] with t ht
  obtain ⟨f,hf,hl⟩ := ht
  exact ⟨f,hf,hl.mono hn⟩

end Curvature.Sharp
