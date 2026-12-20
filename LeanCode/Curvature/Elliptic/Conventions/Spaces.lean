import Curvature.Elliptic.Conventions.Graph

/-!
# Elliptic H¹, H² and X as normed spaces of classes

The first slot of X is the completed homogeneous space represented
isometrically by its gradient. Its canonical L⁶ class recovers the field.
All three spaces have the sum norm on separate derivative orders.
-/

noncomputable section

open MeasureTheory Filter Set
open scoped ENNReal ContDiff Topology Distributions

namespace Curvature.Elliptic

open Sobolev Homogeneous

variable (𝕜 V : Type*) [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [InnerProductSpace 𝕜 V] [SMulCommClass ℝ 𝕜 V] [FiniteDimensional ℝ V]

abbrev H1 := ↥(derivativeGraph (ContinuousLinearMap.id 𝕜 (L2Field V)))

abbrev DotH1 := Homogeneous.DotH1 𝕜 V

abbrev H2 := ↥(derivativeGraph (nextDerivative (ContinuousLinearMap.id 𝕜 (L2Field V))))

abbrev X := ↥(derivativeGraph (gradientClosure 𝕜 V).subtypeL)

variable {𝕜 V}

namespace H1

def value (u : H1 𝕜 V) : L2Field V := u.val.fst

def gradient (u : H1 𝕜 V) : L2Field (Form V) := u.val.snd

theorem weak (u : H1 𝕜 V) : WeakGradient ⊤ u.value u.gradient := u.property

theorem norm_eq (u : H1 𝕜 V) : ‖u‖ = ‖u.value‖ + ‖u.gradient‖ :=
  WithLp.prod_norm_eq_of_L1 u.val

theorem ext {u v : H1 𝕜 V} (he : u.value = v.value) : u = v :=
  derivativeGraph_ext he

def ofWeak (𝕜 : Type*) [RCLike 𝕜] [InnerProductSpace 𝕜 V] [SMulCommClass ℝ 𝕜 V]
    {f : Field V} {G : Field (Form V)} (hf : MemLp f 2) (hg : MemLp G 2)
    (hw : WeakGradient ⊤ f G) : H1 𝕜 V :=
  ⟨WithLp.toLp 1 (hf.toLp f,hg.toLp G),
    WeakGradient.congr_top hw hf.coeFn_toLp.symm hg.coeFn_toLp.symm⟩

theorem ofWeak_ae (𝕜 : Type*) [RCLike 𝕜] [InnerProductSpace 𝕜 V] [SMulCommClass ℝ 𝕜 V]
    {f : Field V} {G : Field (Form V)} (hf : MemLp f 2) (hg : MemLp G 2)
    (hw : WeakGradient ⊤ f G) :
    ⇑(ofWeak 𝕜 hf hg hw).value =ᵐ[volume] f ∧ ⇑(ofWeak 𝕜 hf hg hw).gradient =ᵐ[volume] G :=
  ⟨hf.coeFn_toLp,hg.coeFn_toLp⟩

end H1

namespace H2

def firstOrder (u : H2 𝕜 V) : H1 𝕜 V := u.val.fst

def value (u : H2 𝕜 V) : L2Field V := u.firstOrder.value

def gradient (u : H2 𝕜 V) : L2Field (Form V) := u.firstOrder.gradient

def hessian (u : H2 𝕜 V) : L2Field (Hessian V) := u.val.snd

theorem weak (u : H2 𝕜 V) : WeakGradient ⊤ u.value u.gradient := u.firstOrder.weak

theorem weak_second (u : H2 𝕜 V) : WeakGradient ⊤ u.gradient u.hessian := u.property

theorem ordered (u : H2 𝕜 V) : WeakHessian ⊤ u.value u.hessian :=
  (weak_hessian_eq u.weak ((Lp.memLp u.gradient).locallyIntegrable (by norm_num)
    |>.locallyIntegrableOn _) ((Lp.memLp u.hessian).locallyIntegrable (by norm_num)
    |>.locallyIntegrableOn _)).mpr u.weak_second

theorem norm_eq (u : H2 𝕜 V) : ‖u‖ = ‖u.value‖ + ‖u.gradient‖ + ‖u.hessian‖ := by
  change ‖u.val‖ = ‖u.firstOrder.value‖ + ‖u.firstOrder.gradient‖ + _
  rw [← u.firstOrder.norm_eq,WithLp.prod_norm_eq_of_L1]
  rfl

theorem ext {u v : H2 𝕜 V} (he : u.value = v.value) : u = v :=
  derivativeGraph_ext (H1.ext he)

def ofWeak (𝕜 : Type*) [RCLike 𝕜] [InnerProductSpace 𝕜 V] [SMulCommClass ℝ 𝕜 V]
    {f : Field V} {G : Field (Form V)} {H : Field (Hessian V)} (hf : MemLp f 2)
    (hg : MemLp G 2) (hh : MemLp H 2) (hw : WeakGradient ⊤ f G) (hw' : WeakGradient ⊤ G H) :
    H2 𝕜 V :=
  ⟨WithLp.toLp 1 (H1.ofWeak 𝕜 hf hg hw,hh.toLp H),
    WeakGradient.congr_top hw' hg.coeFn_toLp.symm hh.coeFn_toLp.symm⟩

end H2

namespace X

def base (u : X 𝕜 V) : Homogeneous.Space 𝕜 V := u.val.fst

def value (u : X 𝕜 V) : L6Field V := J 𝕜 u.base

def gradient (u : X 𝕜 V) : L2Field (Form V) := u.base.val

def hessian (u : X 𝕜 V) : L2Field (Hessian V) := u.val.snd

def dot (u : X 𝕜 V) : DotH1 𝕜 V := equivalence 𝕜 V u.base

theorem dot_value (u : X 𝕜 V) : u.dot.value = u.value := DotH1.value_equivalence _

theorem weak (u : X 𝕜 V) : WeakGradient ⊤ u.value u.gradient := J_weak 𝕜 u.base

theorem weak_second (u : X 𝕜 V) : WeakGradient ⊤ u.gradient u.hessian := u.property

theorem ordered (u : X 𝕜 V) : WeakHessian ⊤ u.value u.hessian :=
  (weak_hessian_eq u.weak ((Lp.memLp u.gradient).locallyIntegrable (by norm_num)
    |>.locallyIntegrableOn _) ((Lp.memLp u.hessian).locallyIntegrable (by norm_num)
    |>.locallyIntegrableOn _)).mpr u.weak_second

theorem norm_eq (u : X 𝕜 V) : ‖u‖ = ‖u.gradient‖ + ‖u.hessian‖ :=
  WithLp.prod_norm_eq_of_L1 u.val

theorem ext {u v : X 𝕜 V} (he : u.value = v.value) : u = v :=
  derivativeGraph_ext (J_injective 𝕜 he)

def valueL (𝕜 V : Type*) [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [InnerProductSpace 𝕜 V] [SMulCommClass ℝ 𝕜 V] [FiniteDimensional ℝ V] :
    X 𝕜 V →L[𝕜] L6Field V :=
  (J 𝕜).comp (previousSlot (gradientClosure 𝕜 V).subtypeL)

def gradientL (𝕜 V : Type*) [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [InnerProductSpace 𝕜 V] [SMulCommClass ℝ 𝕜 V] [FiniteDimensional ℝ V] :
    X 𝕜 V →L[𝕜] L2Field (Form V) :=
  (gradientClosure 𝕜 V).subtypeL.comp (previousSlot (gradientClosure 𝕜 V).subtypeL)

def hessianL (𝕜 V : Type*) [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [InnerProductSpace 𝕜 V] [SMulCommClass ℝ 𝕜 V] [FiniteDimensional ℝ V] :
    X 𝕜 V →L[𝕜] L2Field (Hessian V) :=
  nextDerivative (gradientClosure 𝕜 V).subtypeL

theorem exists_of_weak (𝕜 : Type*) [RCLike 𝕜] [InnerProductSpace 𝕜 V] [SMulCommClass ℝ 𝕜 V]
    {f : Field V} {G : Field (Form V)} {H : Field (Hessian V)} (hf : MemLp f 6)
    (hg : MemLp G 2) (hh : MemLp H 2) (hw : WeakGradient ⊤ f G) (hw' : WeakHessian ⊤ f H) :
    ∃ u : X 𝕜 V, ⇑u.value =ᵐ[volume] f ∧ ⇑u.gradient =ᵐ[volume] G ∧ ⇑u.hessian =ᵐ[volume] H := by
  have he := (weak_hessian_eq hw ((hg.locallyIntegrable (by norm_num)).locallyIntegrableOn _)
    ((hh.locallyIntegrable (by norm_num)).locallyIntegrableOn _)).mp hw'
  have hu := WeakGradient.congr_top hw hf.coeFn_toLp.symm hg.coeFn_toLp.symm
  obtain ⟨x,hx,hg'⟩ := Homogeneous.exists_preimage 𝕜 (hf.toLp f) (hg.toLp G) hu
  have hd : WeakGradient ⊤ x.val (hh.toLp H) := by
    rw [hg']
    exact WeakGradient.congr_top he hg.coeFn_toLp.symm hh.coeFn_toLp.symm
  let u : X 𝕜 V := ⟨WithLp.toLp 1 (x,hh.toLp H),hd⟩
  refine ⟨u,?_,?_,hh.coeFn_toLp⟩
  · change ⇑(J 𝕜 x) =ᵐ[volume] f
    rw [hx]
    exact hf.coeFn_toLp
  · change ⇑x.val =ᵐ[volume] G
    rw [hg']
    exact hg.coeFn_toLp

end X
end Curvature.Elliptic
