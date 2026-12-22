import Curvature.Optical.Bootstrap.GraphSource.Interior

/-!
# Lower-order terms of the incoming Bianchi equation

For `st:fd113-1:graph-source`, subtract the incoming trace before
contracting the second slot with the outgoing curvature covector.
The identity for the incoming torsion changes the signs of both
its ordinary and its starred components.
-/

open Set Module Manifold IsManifold
open scoped ContDiff Manifold
noncomputable section

namespace Curvature.Optical

open Sharp (X Cutoff)
open Tensor (oneFormEquiv)
open NormalFoliation

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

namespace Hodge.Geometry

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {s : ℝ} (G : Geometry s E M) {z : ℝ × X} (ht : z.1 ∈ Ioo 0 s)

local notation "q" => G.point z ht
local notation "l" => G.openLift z ht

theorem chiBar_open (u v : X) :
    letI := tangent_finite 𝓘(ℝ,ℝ × E) q
    bilinear (G.d.interior.chiBar q) (l u).val (l v).val = bilinear (G.χBar z) u v := by
  letI := tangent_finite 𝓘(ℝ,E) (G.Φ z).2
  have h := G.chiBar_lift (inside ht) u v
  erw [G.d.chiBar_interior (G.point_domain ht)] at h
  exact h

theorem tauBar_open : G.d.interior.tauBar q = G.τBar z :=
  (G.d.tauBar_interior (G.point_domain ht)).symm.trans (G.tauBar_lift (inside ht)).symm

theorem chiBarHat_open (u v : X) :
    letI := tangent_finite 𝓘(ℝ,ℝ × E) q
    bilinear (G.d.interior.chiBarHat q) (l u).val (l v).val =
      bilinear (G.χBar z - ((1/2 : ℝ) * G.τBar z) • G.metric z) u v := by
  letI := tangent_finite 𝓘(ℝ,ℝ × E) q
  have he : (G.d.interior.screen.fibre q).gamma (l u) (l v) = G.γ z u v :=
    G.d.interior.gamma_eq _ _
  have hτ : G.d.interior.screen.trace G.d.interior.chiBar q = G.τBar z := G.tauBar_open ht
  rw [Negative.chiBarHat,G.d.interior.screen.traceFree_apply G.d.interior.dimension_four,
    hτ,he,G.chiBar_open ht,← G.metric_apply]
  simp only [bilinear_apply,value,map_sub,map_smul,smul_eq_mul]
  ring

end Hodge.Geometry

namespace Bootstrap.GraphSource

open Heat (Profiles)
open CutTrace (first second betaBar sigma)
open Hodge.Geometry (inside)
open Angular (Space)

variable {C : Cutoff} {p : Profiles} {K₀ h η s : ℝ} (A : SmallFace C p K₀ h η s)
    {z : PlaneEvent} (ht : z.1 ∈ Ioo 0 s)

local notation "f" => A.setting.d.interior
local notation "q" => A.setting.point z ht
local notation "l" => A.setting.openLift z ht
local notation "e" => A.setting.e (Prod.fst z) (Prod.snd z)

theorem dot_beta_eq (i : Fin 2) :
    oneFormEquiv _ ((f).screen.dot (f).chiBarHat (f).beta q) (l (e i)).val =
      ∑ j, second A.setting A.HBar i j z * first A.setting A.setting.β j z := by
  letI := tangent_finite 𝓘(ℝ,ℝ × Space) q
  have hp := A.setting.point_domain ht
  have he := A.setting.openLift_ortho ht (A.setting.ortho (inside ht))
  rw [(f).screen.dot_dual hp _ _ (l (e i)),((f).screen.validAt hp).sharpLeft_sum he,map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul,smul_eq_mul,Basis.map_apply,A.setting.chiBarHat_open ht,A.setting.beta_interior ht]
  rfl

theorem bianchiError_eq (i : Fin 2) (o : (f).Oriented)
    (hs : (f).sigmaField o q = sigma A.setting z)
    (hstar : oneFormEquiv _ ((f).star o (f).zetaBar q) (l (e i)).val =
      orientation i * oneFormEquiv _ ((f).zetaBar q) (l (e (flipIndex i))).val) :
    oneFormEquiv _ ((f).bianchiError o q) (l (e i)).val =
      (A.setting.defect z - A.tau z) * betaBar A.setting i z +
      2 * ∑ j, second A.setting A.HBar i j z * first A.setting A.setting.β j z +
      3 * first A.setting A.setting.kappaBar i z * A.setting.ρ z -
      3 * orientation i * first A.setting A.setting.kappaBar (flipIndex i) z * sigma A.setting z := by
  have hd : (f).d q = A.setting.defect z :=
    (A.setting.d.d_interior (A.setting.point_domain ht)).symm
  have hβ : oneFormEquiv _ ((f).betaBar q) (l (e i)).val = betaBar A.setting i z :=
    A.setting.betaBar_interior ht (e i)
  have hζ (j : Fin 2) : oneFormEquiv _ ((f).zetaBar q) (l (e j)).val =
      -first A.setting A.setting.kappaBar j z := by
    rw [Negative.zetaBar,Pi.neg_apply,map_neg,LinearMap.neg_apply,A.setting.kappaBar_open ht]
    rfl
  simp only [Negative.bianchiError,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,Pi.smul_apply',
    map_add,map_sub,map_smul,LinearMap.add_apply,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul]
  rw [hd,A.setting.tau_open ht,hβ,dot_beta_eq A ht,A.setting.rho_interior ht,hs,hstar,hζ,hζ]
  ring

end Bootstrap.GraphSource
end Curvature.Optical
