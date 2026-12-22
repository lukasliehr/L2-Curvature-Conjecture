import Curvature.Optical.Massive.Multiplier.Complex
import Curvature.Sharp.Euclidean.Tuples
import Curvature.Sharp.FrameComparison.Adjoint
import Curvature.Sobolev.ComplexTests

/-!
# Real factors and the isometric complexification of lists

Lemma 76.12 (`st:ff110-1:multiplier`). The weak gradient is
complexified entry by entry. A real list can be multiplied by a
complex factor in its complexification. When the factor and the
list are real the output stays in the original real space.
-/

open Filter MeasureTheory Set TopologicalSpace FourierTransform
open scoped ENNReal NNReal Topology Real
noncomputable section

namespace Curvature.Optical.Massive.Multiplier

open Sharp (X Cutoff H hSize project kernelConstant realProject)
open Sharp.Euclidean (realSize)
open Sobolev (L2Class Hs Gradient HasWeakGradient Complexified embedL2)
open Sobolev.Complexified (embed)

def promote (g : X → Gradient 2 ℝ) (x : X) : Gradient 2 ℂ :=
  WithLp.toLp 2 fun i => (g x i : ℂ)

theorem promote_norm (g : X → Gradient 2 ℝ) (x : X) :
    ‖promote g x‖ = ‖g x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [Sobolev.gradient_norm_sq,Sobolev.gradient_norm_sq]
  exact Finset.sum_congr rfl fun i _ => congrArg (· ^ 2) (Complex.norm_real (g x i))

theorem promote_size (m : X → ℝ) (g : X → Gradient 2 ℝ) :
    size (fun x => (m x : ℂ)) (promote g) = size m g :=
  congrArg₂ (· + ·) (eLpNorm_congr_norm_ae (.of_forall fun x => Complex.norm_real (m x)))
    (eLpNorm_congr_norm_ae (.of_forall (promote_norm g)))

variable {m : X → ℝ} {g : X → Gradient 2 ℝ} (C : Cutoff)

theorem promote_mem (hm : MemLp m ⊤ volume) : MemLp (fun x => (m x : ℂ)) ⊤ volume :=
  ⟨Complex.continuous_ofReal.comp_aestronglyMeasurable hm.1,
    (eLpNorm_congr_norm_ae (.of_forall fun x => Complex.norm_real (m x))).trans_lt hm.2⟩

theorem promote_gradient (hg : MemLp g 2 volume) : MemLp (promote g) 2 volume :=
  memLp_piLp_iff.mpr fun i =>
    ⟨Complex.continuous_ofReal.comp_aestronglyMeasurable (hg.eval_piLp i).1,
      (eLpNorm_congr_norm_ae (.of_forall fun x =>
        Complex.norm_real (g x i))).trans_lt (hg.eval_piLp i).2⟩

theorem promote_weak (hw : HasWeakGradient ⊤ m g) :
    HasWeakGradient ⊤ (fun x => (m x : ℂ)) (promote g) := by
  have hh (i : Fin 2) := (hw.2 i).postcomp Complex.ofRealCLM
  exact ⟨(hh 0).source,hh⟩

variable {E : Type*} [NormedAddCommGroup E]

section Complex
variable [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
local instance : CompleteSpace E := FiniteDimensional.complete ℂ E

include C in
theorem half_real_complex (hm : MemLp m ⊤ volume) (hg : MemLp g 2 volume)
    (hw : HasWeakGradient ⊤ m g) {u v : L2Class 2 E}
    (he : ⇑v =ᵐ[volume] fun x => (m x : ℂ) • u x) :
    hSize (1/2) (𝓕 v : L2Class 2 E) ≤
      ENNReal.ofReal cost * size m g * hSize (1/2) (𝓕 u : L2Class 2 E) := by
  rw [← promote_size]
  exact half_complex C (promote_mem hm) (promote_gradient hg) (promote_weak hw) he

theorem blocks_real_complex (hm : MemLp m ⊤ volume) (hg : MemLp g 2 volume)
    (hw : HasWeakGradient ⊤ m g) {u v : L2Class 2 E}
    (he : ⇑v =ᵐ[volume] fun x => (m x : ℂ) • u x) (k : ℕ) :
    ‖project C k v‖ₑ ≤ ENNReal.ofReal (kernelConstant 1 ^ 2) * size m g *
      ∑' j, decay k j * ‖project C j u‖ₑ := by
  rw [← promote_size]
  exact blocks_complex C (promote_mem hm) (promote_gradient hg) (promote_weak hw) he k

end Complex

section Real
variable [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem embed_product {u v : L2Class 2 E}
    (he : ⇑v =ᵐ[volume] fun x => m x • u x) :
    ⇑(embedL2 v) =ᵐ[volume] fun x => (m x : ℂ) • embedL2 u x := by
  filter_upwards [Sobolev.embedL2_ae v,Sobolev.embedL2_ae u,he] with x hv hu hx
  rw [hv,hu,hx,map_smul,Complex.coe_smul]

theorem embed_block (k : ℕ) (u : L2Class 2 E) :
    ‖project C k (embedL2 u)‖ₑ = ‖realProject C k u‖ₑ := by
  rw [← Sharp.embed_realProject,← ofReal_norm,Sobolev.norm_embedL2,ofReal_norm]

include C in
theorem half_mixed {a : X → ℂ} {b : X → Gradient 2 ℂ}
    (hm : MemLp a ⊤ volume) (hg : MemLp b 2 volume) (hw : HasWeakGradient ⊤ a b)
    {u : L2Class 2 E} {v : L2Class 2 (Complexified E)}
    (he : ⇑v =ᵐ[volume] fun x => a x • embed (u x)) :
    hSize (1/2) (𝓕 v : L2Class 2 (Complexified E)) ≤
      ENNReal.ofReal cost * size a b * realSize (1/2) u := by
  refine half_complex C hm hg hw (u := embedL2 u) ?_
  filter_upwards [he,Sobolev.embedL2_ae u] with x hx h'
  rw [hx,h']

theorem blocks_mixed {a : X → ℂ} {b : X → Gradient 2 ℂ}
    (hm : MemLp a ⊤ volume) (hg : MemLp b 2 volume) (hw : HasWeakGradient ⊤ a b)
    {u : L2Class 2 E} {v : L2Class 2 (Complexified E)}
    (he : ⇑v =ᵐ[volume] fun x => a x • embed (u x)) (k : ℕ) :
    ‖project C k v‖ₑ ≤ ENNReal.ofReal (kernelConstant 1 ^ 2) * size a b *
      ∑' j, decay k j * ‖realProject C j u‖ₑ := by
  simp_rw [← embed_block]
  refine blocks_complex C hm hg hw (u := embedL2 u) ?_ k
  filter_upwards [he,Sobolev.embedL2_ae u] with x hx h'
  rw [hx,h']

include C in
theorem half_real (hm : MemLp m ⊤ volume) (hg : MemLp g 2 volume)
    (hw : HasWeakGradient ⊤ m g) {u v : L2Class 2 E}
    (he : ⇑v =ᵐ[volume] fun x => m x • u x) :
    realSize (1/2) v ≤ ENNReal.ofReal cost * size m g * realSize (1/2) u :=
  half_real_complex C hm hg hw (embed_product he)

theorem blocks_real (hm : MemLp m ⊤ volume) (hg : MemLp g 2 volume)
    (hw : HasWeakGradient ⊤ m g) {u v : L2Class 2 E}
    (he : ⇑v =ᵐ[volume] fun x => m x • u x) (k : ℕ) :
    ‖realProject C k v‖ₑ ≤ ENNReal.ofReal (kernelConstant 1 ^ 2) * size m g *
      ∑' j, decay k j * ‖realProject C j u‖ₑ := by
  simpa only [embed_block] using blocks_real_complex C hm hg hw (embed_product he) k

end Real
end Curvature.Optical.Massive.Multiplier
