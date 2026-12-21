import Curvature.Registration.Graph.Smooth

/-!
# Differentiating the inverse identities

For `st:registration:graph-identities`, push a vector in real time
and space through the graph lift. Its clock component is the input
time component. Its image under Y has the height differential and
unchanged spatial components.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped Manifold ContDiff Topology
noncomputable section

namespace Curvature.Registration
open Harmonic (X)
open Temporal (Leaf Model)
open Sobolev (axis)

local notation "S" => 𝓘(ℝ,X)
local notation "A" => 𝓘(ℝ,Model)
local notation "B" => 𝓘(ℝ,Einstein.X)

variable {E H M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} {g : BilinearField I M}
    {J : Time.Domain} {t : M → ℝ} {Y : M → Einstein.X}
    {G : Einstein.X → Chart.Form Einstein.X} {N₀ : Einstein.X → Einstein.X}
    {U₁ : Set Einstein.X} {ψ : Model → M} {η : Model → ℝ} {D : Set Model} {z : Model}

namespace SectionOn

variable (h : SectionOn t Y ψ η D) (ho : IsOpen D) (hz : z ∈ D)
    (hψ : ContMDiffOn A I ∞ ψ D)

include h ho hz hψ

theorem clock_deriv (ht : ContMDiff I 𝓘(ℝ,ℝ) 1 t) (v : Model) :
    mvfderiv I t (ψ z) (mfderiv A I ψ z v) = v.1 := by
  have he : t ∘ ψ =ᶠ[𝓝 z] Prod.fst := (ho.eventually_mem hz).mono (h.time · ·)
  have hc := (hψ.contMDiffAt (ho.mem_nhds hz)).mdifferentiableAt (by simp)
  have hd := mfderiv_comp_apply z (ht.mdifferentiable one_ne_zero (ψ z)) hc v
  rw [he.mfderiv_eq (I := A) (I' := 𝓘(ℝ,ℝ)),mfderiv_eq_fderiv,hasFDerivAt_fst.fderiv] at hd
  exact hd.symm

theorem vector_deriv (hη : ContDiffOn ℝ ∞ η D) (hY : ContMDiff I B ∞ Y) (v : Model) :
    mvfderiv I Y (ψ z) (mfderiv A I ψ z v) = Einstein.spacetime (fderiv ℝ η z v,v.2) := by
  let L := fun w : Model => (η w,w.2)
  have he : Y ∘ ψ =ᶠ[𝓝 z] Einstein.spacetime ∘ L :=
    (ho.eventually_mem hz).mono (h.value · ·)
  have hc := (hψ.contMDiffAt (ho.mem_nhds hz)).mdifferentiableAt (by simp)
  have hd := mfderiv_comp_apply z (hY.mdifferentiable (by simp) (ψ z)) hc v
  have hL : HasFDerivAt L ((fderiv ℝ η z).prod (ContinuousLinearMap.snd ℝ ℝ X)) z :=
    ((hη.contDiffAt (ho.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt.prodMk hasFDerivAt_snd
  rw [he.mfderiv_eq (I := A) (I' := B),mfderiv_eq_fderiv,
    (Einstein.spacetime.hasFDerivAt.comp z hL).fderiv] at hd
  exact hd.symm

theorem time_push (hη : ContDiffOn ℝ ∞ η D) (hY : ContMDiff I B ∞ Y) :
    mvfderiv I Y (ψ z) (mfderiv A I ψ z (1,0)) = fderiv ℝ η z (1,0) • axis 0 := by
  rw [h.vector_deriv ho hz hψ hη hY,← Einstein.spacetime_time,← map_smul]
  simp [Prod.smul_mk]

theorem spatial_push (hη : ContDiffOn ℝ ∞ η D) (hY : ContMDiff I B ∞ Y) (i : Fin 3) :
    mvfderiv I Y (ψ z) (mfderiv A I ψ z (0,axis i)) =
      fderiv ℝ η z (0,axis i) • axis 0 + axis i.succ := by
  rw [h.vector_deriv ho hz hψ hη hY,← Einstein.spacetime_time,← Einstein.spacetime_space i,
    ← map_smul,← map_add]
  simp [Prod.smul_mk,Prod.mk_add_mk]

end SectionOn

namespace Physical
variable [FiniteDimensional ℝ E] [IsManifold I ∞ M]
    [TopologicalSpace N] [ChartedSpace X N]
    [T2Space M] [SecondCountableTopology M] [T2Space N] [SecondCountableTopology N]
    [ConnectedSpace N] [IsManifold S ∞ N]
    {F : ℝ × N → M} {T : ℝ} {γ : BilinearField S N}
    [∀ s : J, ChartedSpace X (Leaf J t s)] [∀ s : J, IsManifold S ∞ (Leaf J t s)]
    (P : Physical I g J t F 0 T γ)

include P

theorem normal_pairing {p : M} (hp : R1At I g t Y G N₀ U₁ p) (v : TangentSpace I p) :
    G (Y p) (pushedNormal I g t Y p) (mvfderiv I Y p v) =
      -lapse I g t p * mvfderiv I t p v := by
  rw [pushedNormal,← hp.metric,normal,map_smul (g p),smul_apply,
    P.space.slab.metric.gradient_pairing,smul_eq_mul]

theorem height_derivatives (hY : ContMDiff I B ∞ Y) (h₀ : FutureAxis G N₀ U₁)
    (h : SectionOn t Y ψ η D) (ho : IsOpen D) (hz : z ∈ D)
    (hψ : ContMDiffOn A I ∞ ψ D) (hη : ContDiffOn ℝ ∞ η D)
    (hp : R1At I g t Y G N₀ U₁ (ψ z)) :
    let S₀ := pushedNormal I g t Y (ψ z)
    let B₀ := G (Einstein.point (η z) z.2)
    fderiv ℝ η z (1,0) = lapse I g t (ψ z) / (-B₀ S₀ (axis 0)) ∧
    0 < fderiv ℝ η z (1,0) ∧
    (∀ i : Fin 3, fderiv ℝ η z (0,axis i) = B₀ S₀ (axis i.succ) / (-B₀ S₀ (axis 0))) ∧
    P.orientation.future (ψ z) (mfderiv A I ψ z (1,0)) := by
  dsimp only
  rw [← h.value z hz]
  have hden := P.denominator_pos h₀ hp
  have ht := h.time_push ho hz hψ hη hY
  have hv := h.clock_deriv ho hz hψ P.space.slab.clock
  have he : fderiv ℝ η z (1,0) = lapse I g t (ψ z) /
      (-G (Y (ψ z)) (pushedNormal I g t Y (ψ z)) (axis 0)) := by
    apply (eq_div_iff hden.ne').mpr
    have H := P.normal_pairing hp (mfderiv A I ψ z (1,0))
    rw [ht,map_smul,smul_eq_mul,hv,mul_one] at H
    rw [mul_neg,H,neg_neg]
  have hpos := he.symm ▸ div_pos (P.space.slab.lapse_pos _) hden
  refine ⟨he,hpos,?_,?_⟩
  · intro i
    apply (eq_div_iff hden.ne').mpr
    have H := P.normal_pairing hp (mfderiv A I ψ z (0,axis i))
    rw [h.spatial_push ho hz hψ hη hY,map_add,map_smul,smul_eq_mul,hv,mul_zero] at H
    rw [mul_neg]
    exact neg_eq_iff_add_eq_zero.mpr H
  · rw [P.future_iff,hv]
    refine ⟨?_,zero_lt_one⟩
    rw [Timelike,hp.metric,ht,map_smul (G (Y (ψ z))),smul_apply,map_smul,smul_eq_mul,smul_eq_mul]
    exact mul_neg_of_pos_of_neg hpos (mul_neg_of_pos_of_neg hpos (h₀ _ hp.mem).1)

end Physical
end Curvature.Registration
