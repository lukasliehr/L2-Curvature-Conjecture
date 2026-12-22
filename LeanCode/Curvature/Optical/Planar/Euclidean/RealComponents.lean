import Curvature.Optical.Planar.Euclidean.Components

/-!
# Multiplication of real lists using the actual spatial gradient

Complexification preserves the gradient length and the mixed Q
norm. The component hypothesis can be read directly on individual
real coordinates or supplied by the common weak list gradient.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal Topology
noncomputable section

namespace Curvature.Optical.Planar.Euclidean

open Sharp (X Cutoff slab time coord complexBasis)
open Sharp.Lists (gradPost)
open Sobolev (L2Class Gradient Complexified embedGradient)
open Sobolev.Complexified (embed)

variable {T : ℝ} (C : Cutoff) {ι κ : Type*} [Fintype ι] [Fintype κ]
    {V W E : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (b : OrthonormalBasis ι ℝ V) (d : OrthonormalBasis κ ℝ W)
    {v : ℝ × X → V} {g : ℝ × X → Gradient 2 V} {h : ℝ × X → W}

def RealComponents (T : ℝ) (v : ℝ × X → V) (g : ℝ × X → Gradient 2 V) : Prop :=
  Components (complexBasis b) T (embed ∘ v) (embedGradient ∘ g)

theorem real_components_iff : RealComponents b T v g ↔
    ∀ i, Sharp.HasM T (fun z => (b.repr (v z) i : ℂ))
      (fun z => WithLp.toLp 2 fun a => (b.repr (g z a) i : ℂ)) := by
  have he (i : ι) (x : V) : coord (complexBasis b) i (embed x) = (b.repr x i : ℂ) :=
    Sharp.complexBasis_repr b x i
  have hg (i : ι) :
      gradPost ((coord (complexBasis b) i).restrictScalars ℝ) ∘ (embedGradient ∘ g) =
        (fun z => WithLp.toLp 2 fun a => (b.repr (g z a) i : ℂ)) :=
    funext fun _ => PiLp.ext fun _ => he i _
  unfold RealComponents Components
  simp_rw [hg,Function.comp_def,he]

theorem Q_embed (T : ℝ) (v : ℝ × X → V) : Sharp.Q T (embed ∘ v) = Sharp.Q T v := by
  unfold Sharp.Q Sharp.xt
  refine eLpNorm_congr_ae (.of_forall fun x => ?_)
  exact eLpNorm_congr_norm_ae (.of_forall fun t => embed.norm_map (v (t,x)))

theorem grad_embed (T : ℝ) (g : ℝ × X → Gradient 2 V) :
    eLpNorm (embedGradient ∘ g) 2 (slab T) = eLpNorm g 2 (slab T) :=
  eLpNorm_congr_norm_ae (.of_forall fun _ => Sobolev.norm_embedGradient _)

theorem of_real_sliceGradient (hm : AEStronglyMeasurable v (slab T)) (hq : Sharp.Q T v < ⊤)
    (hg : Sharp.Euclidean.SliceGradient T v g) : RealComponents b T v g := by
  refine of_sliceGradient (complexBasis b) (embed.continuous.comp_aestronglyMeasurable hm)
    ((Q_embed _ _).trans_lt hq) ⟨?_,?_⟩
  · exact memLp_piLp_iff.mpr fun i => Complexified.memLp_embed_iff.mpr (hg.mem.eval_piLp i)
  · filter_upwards [hg.weak] with t ht
    exact ⟨embed.toContinuousLinearMap.locallyIntegrableOn_comp ht.1,
      fun i => Sobolev.weakDeriv_embed_iff.mpr (ht.2 i)⟩

theorem real_multiplier (β : V →L[ℝ] W →L[ℝ] E) (hT : 0 < T)
    (hv : RealComponents b T v g) (hh : MemLp h 2 (slab T))
    (hf : Bands.realFourier C 2 T h < ⊤) :
    let F := fun z => β (v z) (h z)
    Output T F ∧ Bands.realFourier C ⊤ T (Sharp.primitive T F) ≤
      ENNReal.ofReal (mass b d β * multiplierCost) *
        (eLpNorm g 2 (slab T) + Sharp.Q T v) * Bands.realFourier C 2 T h := by
  intro F
  have hh' : MemLp (embed ∘ h) 2 (slab T) := Complexified.memLp_embed_iff.mpr hh
  have hf' := (fourier_embed C 2 T h).trans_lt hf
  rw [← grad_embed T g,← Q_embed T v,← fourier_embed C 2 T h,
    ENNReal.ofReal_mul (mass_nonneg b d β),mass_eq,mul_assoc,mul_assoc,
    ← mul_assoc (ENNReal.ofReal multiplierCost)]
  exact assemble_real hT (coeff b d β)
    (fun ij => multiplier_components C (complexBasis b) (complexBasis d) hT hv hh' hf' ij.1 ij.2)
    (fun z => bilinear_embed b d β (v z) (h z))

end Curvature.Optical.Planar.Euclidean
