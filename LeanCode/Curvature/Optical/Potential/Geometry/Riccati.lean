import Curvature.Optical.Acceleration.Bridge
import Curvature.Optical.Acceleration.Decomposition

/-!
# The outgoing Riccati row in the product chart

For `st:fd096-1:acceleration-potential` use the negative-time phase
on the interior. The projected derivative is the coordinate derivative
of the full projected extension, with both connection corrections.
The quadratic term raises the first slot of χ in the screen metric.
-/

open Filter Module Set Manifold IsManifold TopologicalSpace
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical

open NormalFoliation Atlas

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

local notation "S" => 𝓘(ℝ,E)
local notation "A" => 𝓘(ℝ,ℝ × E)
local notation "D" => ℝ × E

namespace Negative

variable {I : Opens ℝ} {a : Data (E := E) I M} {O : Set (I × M)}
    (f : Negative a O) {p : I × M}

theorem riccati_entries {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι ℝ D)
    (hp : p ∈ O) (u v : (f.screen.fibre p).plane) :
    letI := tangent_finite A p
    bilinear (f.screen.derivative b f.L f.chi p) u.val v.val =
      -a.smooth.four p (f.L p) u.val (f.L p) v.val -
      bilinear (f.chi p) (a.smooth.vectorDerivative f.L p u.val) v.val -
      f.d p * bilinear (f.chi p) u.val v.val := by
  letI := tangent_finite A p
  have he : bilinear (f.chiSquare p) u.val v.val =
      bilinear (f.chi p) (a.smooth.vectorDerivative f.L p u.val) v.val := by
    rw [f.phase.generator_square hp u.property v.property,f.phase.chi_apply,
      Screen.proj_eq _ v.property,
      f.phase.cov_proj_pair hp v.property _ (f.phase.generator_D_null hp _)]
  rw [(f.signed_riccati b hp).1,← f.alpha_apply,← he]
  simp only [bilinear_apply,value,map_sub,map_neg,map_smul,smul_eq_mul]
  ring

end Negative

namespace ClosedData

variable {a c : ℝ} (d : ClosedData a c E M) {χ : OpenPartialHomeomorph M E}
    {p : ℝ × M} {q : times a c × M}

theorem riccati_open_chart (hχ : χ ∈ maximalAtlas S ∞ M) (hq : includeInterior q ∈ d.Ω)
    (hx : q.2 ∈ χ.source) (u v : (d.interior.screen.fibre q).plane) :
    let z := coords χ (includeInterior q)
    let x := linear hχ hx u.val
    let y := linear hχ hx v.val
    d.gradTwoIn χ (d.chiIn χ) z (d.LIn χ z) x y =
      -d.alphaIn χ z x y - d.chiIn χ z (d.covIn χ (d.LIn χ) z x) y -
        d.dIn χ z * d.chiIn χ z x y := by
  letI := tangent_finite A q
  let b := finBasis ℝ D
  have hp := d.interior_mem hq
  have hD := d.twoDerivative_open hχ hq hx (d.interior.phase.isForm_chi b)
    (d.chiIn_ext hχ hp hx) (fun r hr hr' x y => by
      letI := tangent_finite A r
      rw [← bilinear_apply,d.chi_open_chart hχ hr hr']) d.interior.L u v
  have hL : linear hχ hx (d.interior.L q) = d.LIn χ (coords χ (includeInterior q)) :=
    (d.outgoing.agrees χ hχ q hq hx).symm
  have hY : linear hχ hx (d.ambient.smooth.vectorDerivative d.interior.L q u.val) =
      d.covIn χ (d.LIn χ) (coords χ (includeInterior q)) (linear hχ hx u.val) :=
    (d.outgoing.open_chart hχ hq hx u.val).symm
  have hd : d.interior.d q = d.dIn χ (coords χ (includeInterior q)) :=
    (d.d_interior hq).symm.trans (d.d_coordinates hχ hp hx)
  have he := d.interior.riccati_entries b hq u v
  rw [hD,← d.curvature_box hχ hx,d.chi_open_chart hχ hq hx,d.chi_open_chart hχ hq hx,
    hL,hY,hd] at he
  dsimp only
  rw [alphaIn,d.tensorIn_apply]
  exact he

theorem riccati_chart (hχ : χ ∈ maximalAtlas S ∞ M) (hp : p ∈ d.domain)
    (ht : p.1 ∈ Ioo a c) (hx : p.2 ∈ χ.source) (u v : (d.screenIn hχ hp hx).plane) :
    let z := coords χ p
    d.gradTwoIn χ (d.chiIn χ) z (d.LIn χ z) u.val v.val =
      -d.alphaIn χ z u.val v.val - d.chiIn χ z (d.chiSharpIn hχ hp hx u).val v.val -
        d.dIn χ z * d.chiIn χ z u.val v.val := by
  let q : times a c × M := (⟨p.1,ht⟩,p.2)
  have hq : includeInterior q ∈ d.Ω := hp.2
  let P := d.interior.screen.validAt (p := q) hq
  let K := linear hχ hx
  have hl (w : (d.screenIn hχ hp hx).plane) : K (P.project (K.symm w.val)).val = w.val := by
    rw [Screen.Valid.project_coe,← d.proj_interior hq]
    refine (d.proj_coordinates hχ hp hx (K.symm w.val)).trans ?_
    rw [K.apply_symm_apply,d.projIn_eq hχ hp hx,Screen.proj_eq _ w.property]
  have h := d.riccati_open_chart hχ hq hx (P.project (K.symm u.val)) (P.project (K.symm v.val))
  dsimp only [q,includeInterior] at h
  have h₁ := hl u
  have h₂ := hl v
  dsimp only [K] at h₁ h₂
  rw [h₁,h₂] at h
  have he : d.chiIn χ (coords χ p) (d.chiSharpIn hχ hp hx u).val v.val =
      d.chiIn χ (coords χ p) (d.covIn χ (d.LIn χ) (coords χ p) u.val) v.val := by
    rw [chiIn_apply,chiIn_apply,d.projIn_eq hχ hp hx,
      Screen.proj_eq _ (d.chiSharpIn hχ hp hx u).property]
    rfl
  dsimp only
  rw [he]
  exact h

end ClosedData
end Curvature.Optical
