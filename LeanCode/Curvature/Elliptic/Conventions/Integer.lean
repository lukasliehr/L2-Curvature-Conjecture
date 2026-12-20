import Curvature.Elliptic.Conventions.Spaces
import Curvature.Extension.Ball.Density.Approximation.Norms

/-!
# Comparing the elliptic and Fourier integer-order classes

The membership equivalence uses the ordered derivative tuples. The
elliptic norms remain sums of the separate orders throughout.
-/

noncomputable section

open MeasureTheory Filter Set TopologicalSpace
open scoped ENNReal

namespace Curvature.Elliptic

open Sobolev Curvature.Extension.Ball.Density

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

private theorem ordered_iff {k : ℕ} (hk : k ≤ 2) (f : L2Field V) [CompleteSpace V] :
    (∃ G H, OrderedData ⊤ k 2 (⇑f) G H) ↔ HasL2Partials k f := by
  classical
  rw [ordered_iff_cartesian hk (by norm_num)]
  constructor
  · rintro ⟨U,hU⟩ α hα
    obtain ⟨hw,hm⟩ := hU α hα
    rw [Opens.coe_top,Measure.restrict_univ] at hm
    exact ⟨hm.toLp _,HasWeakDeriv.congr hw EventuallyEq.rfl
      (ae_restrict_of_ae hm.coeFn_toLp.symm)⟩
  · intro h
    choose g hg using h
    refine ⟨fun α ↦ if hα : α ∈ indices 3 k then ⇑(g α hα) else 0, fun α ha ↦ ?_⟩
    dsimp only
    rw [dif_pos ha,Opens.coe_top,Measure.restrict_univ]
    exact ⟨hg α ha,Lp.memLp _⟩

variable (𝕜 : Type*) [RCLike 𝕜] [InnerProductSpace 𝕜 V] [SMulCommClass ℝ 𝕜 V]
    [FiniteDimensional ℝ V]

theorem H1.membership (f : L2Field V) :
    (∃ u : H1 𝕜 V, u.value = f) ↔ HasL2Partials 1 f := by
  rw [← ordered_iff (by decide : 1 ≤ 2)]
  constructor
  · rintro ⟨u,rfl⟩
    refine ⟨u.gradient,0,?_,?_,MemLp.zero, fun _ ↦ u.weak,fun h ↦ by omega⟩
    · exact (Lp.memLp _).restrict _
    · exact (Lp.memLp _).restrict _
  · rintro ⟨G,_,hG⟩
    have hg : MemLp G 2 := by simpa using hG.first
    have hu := hG.gradient le_rfl
    exact ⟨⟨WithLp.toLp 1 (f,hg.toLp G),WeakGradient.congr_top hu EventuallyEq.rfl
      hg.coeFn_toLp.symm⟩,rfl⟩

theorem H2.membership (f : L2Field V) :
    (∃ u : H2 𝕜 V, u.value = f) ↔ HasL2Partials 2 f := by
  rw [← ordered_iff le_rfl]
  constructor
  · rintro ⟨u,rfl⟩
    exact ⟨u.gradient,u.hessian,(Lp.memLp _).restrict _,(Lp.memLp _).restrict _,
      (Lp.memLp _).restrict _, fun _ ↦ u.weak, fun _ ↦ u.ordered⟩
  · rintro ⟨G,H,hG⟩
    have hg : MemLp G 2 := by simpa using hG.first
    have hh : MemLp H 2 := by simpa using hG.second
    have hu := hG.gradient (by decide)
    have h₁ := (weak_hessian_eq hu ((hg.locallyIntegrable (by norm_num)).locallyIntegrableOn _)
      ((hh.locallyIntegrable (by norm_num)).locallyIntegrableOn _)).mp (hG.hessian le_rfl)
    let u : H1 𝕜 V := ⟨WithLp.toLp 1 (f,hg.toLp G),
      WeakGradient.congr_top hu EventuallyEq.rfl hg.coeFn_toLp.symm⟩
    exact ⟨⟨WithLp.toLp 1 (u,hh.toLp H), WeakGradient.congr_top h₁ hg.coeFn_toLp.symm
      hh.coeFn_toLp.symm⟩,rfl⟩

section Real
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem H1.real_fourier_iff (f : L2Field E) :
    (∃ u : H1 ℝ E, u.value = f) ↔
      f ∈ range ⇑(Hs.realPhysical (Nat.cast_nonneg 1)) :=
  (H1.membership ℝ _).trans (Hs.mem_real_integer_iff 1 f).symm

theorem H2.real_fourier_iff (f : L2Field E) :
    (∃ u : H2 ℝ E, u.value = f) ↔
      f ∈ range ⇑(Hs.realPhysical (Nat.cast_nonneg 2)) :=
  (H2.membership ℝ _).trans (Hs.mem_real_integer_iff 2 f).symm

end Real

section Complex
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
attribute [local instance] InnerProductSpace.complexToReal

theorem H1.complex_fourier_iff (f : L2Field E) :
    (∃ u : H1 ℂ E, u.value = f) ↔ f ∈ range ⇑(Hs.physical (Nat.cast_nonneg 1)) :=
  (H1.membership ℂ _).trans (Hs.mem_integer_iff 1 f).symm

theorem H2.complex_fourier_iff (f : L2Field E) :
    (∃ u : H2 ℂ E, u.value = f) ↔ f ∈ range ⇑(Hs.physical (Nat.cast_nonneg 2)) :=
  (H2.membership ℂ _).trans (Hs.mem_integer_iff 2 f).symm

end Complex
end Curvature.Elliptic
