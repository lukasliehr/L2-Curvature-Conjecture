import Curvature.NormalRecord.Geometry

/-!
# The shared fields of the normal record

For `st:fd180-1:normal-record`. The normal product `𝒳(t,x)` identifies the slab with `[0,S] × ℝ³`.
It pulls back the metric to `-n²dt² + g_t` and the adapted frame to `(n⁻¹∂_t,e₁,e₂,e₃)`. At the
initial cap the pair is `(g_CE(4x),4q k_CE(4x))` and the prepared seed U gives the phases. The faces
of the signed phases have the energy measure `n dt dA_t` and the own-face measure `dt dA_t`.
-/

open Filter MeasureTheory Set IsManifold Manifold
open scoped ENNReal ContDiff Manifold Topology RealInnerProductSpace Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.NormalRecord.Record

open Angular (Sphere)
open Harmonic (X)
open Initial.Annulus (Parameters)
open Optical.Lapse (Labels.push slab)
open Strategy (FixedIndex Sign)
open Strategy.Selected (joined signed)

local notation "A₄" => 𝓡∂ 4
local notation "S₃" => 𝓘(ℝ,X)

universe u

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}
    {L : Low p} {μ : Multipliers L} {ε : ℝ} (N : Record.{u} μ ε)

/-- The normal product `𝒳` in the original labels. -/
abbrev product : ℝ × X → N.datum.R.S.M := N.datum.R.S.coords N.datum.R.label

/-- The corestrictions `𝒳_t` are diffeomorphisms onto the leaves with `𝒳(t,x) = j_t(𝒳_t(x))`, the
clock and the label map are the inverse of `𝒳`, and `𝒳` is the flow product of the slab. -/
theorem product_maps :
    NormalLapse.Product (V := X) A₄ N.datum.R.S.g N.datum.R.S.J N.datum.R.S.t N.product ∧
    (∀ (t : N.datum.R.S.J) x,
      N.product (t,x) = N.datum.R.S.j t (N.datum.R.S.labels N.datum.R.label t x) ∧
      N.datum.R.S.t (N.product (t,x)) = t ∧
      N.datum.development.product.label (N.product (t,x)) = x) ∧
    ∀ y, N.product (N.datum.R.S.t y,N.datum.development.product.label y) = y :=
  ⟨N.datum.R.S.coords_product N.datum.R.label,
    fun t x => (N.datum.product_maps.1 t x).2,N.datum.product_maps.2.1⟩

/-- The tensors `g(t) = 𝒳_t^* g_t`, `k(t) = 𝒳_t^* k_t` and the lapse `n(t) = n ∘ j_t ∘ 𝒳_t`. -/
theorem leaf_fields (t : N.datum.R.S.J) :
    N.datum.framed.leafMetric t =
      inducedField S₃ S₃ (N.datum.R.S.labels N.datum.R.label t) (N.datum.R.S.h t) ∧
    (∀ x v w : X, N.datum.framed.product.k (t,x) v w =
      inducedField S₃ S₃ (N.datum.R.S.labels N.datum.R.label t) (N.datum.R.S.k t) x v w) ∧
    ∀ x, N.datum.framed.n (t,x) = N.datum.R.S.n (N.product (t,x)) := N.datum.leaf_fields t

/-- In the original labels the metric is `-n²dt² + g_t` and the frame is `T = n⁻¹∂_t` with three
spatial fields, which `d𝒳` maps to the adapted frame of the slab. The frame is Coulomb. -/
theorem frame_fields {z : ℝ × X} (hz : z ∈ slab N.S) :
    (∀ v w, N.datum.framed.metric z v w = -(N.datum.framed.n z) ^ 2 * v.1 * w.1 +
      N.datum.framed.g z v.2 w.2 ∧ N.datum.framed.metric z v w =
        N.datum.R.S.g (N.product z) (Labels.push A₄ N.datum.R.S.g N.datum.R.S.t N.product z v)
          (Labels.push A₄ N.datum.R.S.g N.datum.R.S.t N.product z w)) ∧
    N.datum.framed.e 0 z = ((N.datum.framed.n z)⁻¹,0) ∧
    (∀ i : Fin 3, (N.datum.framed.e i.succ z).1 = 0) ∧
    (∀ ν, Labels.push A₄ N.datum.R.S.g N.datum.R.S.t N.product z (N.datum.framed.e ν z) =
      N.datum.R.S.e ν (N.product z)) ∧
    N.datum.R.S.setting.Coulomb ∧ N.datum.framed.Coulomb :=
  ⟨fun v w => ⟨N.datum.framed.metric_apply z v w,
      Optical.Lapse.Labels.metric_push (N.datum.R.S.coords_product N.datum.R.label) hz v w⟩,
    N.datum.framed.adapted z hz,N.datum.framed.spatial_time hz,
    Optical.Lapse.Labels.e_push (P := N.datum.R.S.coords_product N.datum.R.label)
      (C := N.datum.R.S.setting) hz,
    N.datum.R.small.coulomb,N.datum.geometry.coulomb⟩

/-- The spatial frame in the labels is the one which `dj_t ∘ d𝒳_t` maps to the adapted frame. -/
theorem spatial_frame {t : ℝ} (ht : t ∈ Icc 0 N.S) (x : X) (i : Fin 3) (v : X) :
    mfderiv S₃ A₄ (NormalLapse.leaf N.product t) x v = N.datum.R.S.frame (N.product (t,x)) i.succ ↔
      v = (N.datum.framed.e i.succ (t,x)).2 := N.graph.2.2.2.1 t ht x i v

/-- The initial pair in the labels `x = X/4` is `(g_CE(4x),4q k_CE(4x))`. -/
theorem cap_pair (x : X) :
    N.datum.framed.g (0,x) = RicciCoordinates.form
      (Extension.Classical.matrixField (joined N.datum.D).g ((4:ℝ) • x)) ∧
    ∀ v w, N.datum.framed.product.k (0,x) v w = RicciCoordinates.form ((4 * N.datum.s.val) •
      Extension.Classical.matrixField (joined N.datum.D).k ((4:ℝ) • x)) v w :=
  N.datum.cap_dilation x

/-- The input of the signed cap is the unsigned input with its second form multiplied by q. -/
theorem cap_input : N.datum.input.d.domain = N.datum.D.d.domain ∧
    N.datum.input.d.g = N.datum.D.d.g ∧ N.datum.input.d.k = N.datum.s.val • N.datum.D.d.k :=
  Strategy.Selected.signed_input N.datum.D N.datum.s

/-- The phases on the slab: both are jointly smooth with `T u_σ = -σ|du_σ|` and `|du_σ| > 0`. -/
theorem phase_equation (σ : Sign) :
    SmoothScalar ((𝓡∂ 4).prod (𝓡 2)) (N.datum.R.phases.u σ) ∧ ∀ (θ : Sphere) (y : N.datum.R.S.M),
      0 < Coarea.slope A₄ N.datum.R.S.g N.datum.R.S.t (fun q => N.datum.R.phases.u σ (q,θ)) y ∧
      mvfderiv A₄ (fun q => N.datum.R.phases.u σ (q,θ)) y (N.datum.R.S.e 0 y) =
        -σ.val * Coarea.slope A₄ N.datum.R.S.g N.datum.R.S.t
          (fun q => N.datum.R.phases.u σ (q,θ)) y :=
  ⟨N.datum.R.phases.smooth σ,fun θ y => ⟨N.datum.R.phases.positive σ θ y,by
    rw [N.datum.R.S.e_zero]
    exact N.datum.R.phases.equation σ θ y⟩⟩

/-- The cap values `u_-(0,x,ω) = U(x,ω)`, `u_+(0,x,ω) = -U(x,-ω)` and the reference seed
`u_in(x,ω) = -U(x,-ω)`. At cap size zero the seed is `U = x·ω`. -/
theorem cap_phases (x : X) (θ : Sphere) :
    N.datum.R.phases.u ⟨-1,Or.inl rfl⟩ (N.product (0,x),θ) = N.datum.U (x,θ) ∧
    N.datum.R.phases.u ⟨1,Or.inr rfl⟩ (N.product (0,x),θ) = -N.datum.U (x,-θ) ∧
    N.datum.R.seed (N.datum.R.label x,θ) = -N.datum.U (x,-θ) ∧
    (N.capSize = 0 → N.datum.U (x,θ) = ⟪x,θ.val⟫) :=
  ⟨(N.datum.cap_phases x θ).1,(N.datum.cap_phases x θ).2,N.datum.seed x θ,fun h =>
    L.choices.U_zero N.datum.input N.datum.threshold ((N.capSize_le.2.2.2 N.datum.s).trans h) x θ⟩

/-- The prepared seed: before gluing, the auxiliary graph is inverted in x in the chosen horizontal
basis. -/
theorem seed_graph :
    type_of% (L.choices.U_graph N.datum.input N.datum.threshold) :=
  L.choices.U_graph N.datum.input N.datum.threshold

private theorem lapse_measurable : Measurable fun q => ENNReal.ofReal (N.datum.R.S.n q) :=
  N.datum.R.S.n_smooth.mdifferentiable.continuous.measurable.ennreal_ofReal

/-- The spacetime measure is `dV = n dt dμ_t` in the original labels. -/
theorem lintegral_volume {G : N.datum.R.S.M → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ q, G q ∂N.datum.R.S.dM = ∫⁻ r in Icc 0 N.S, ∫⁻ x, G (N.product (r,x)) *
      ENNReal.ofReal (N.datum.framed.n (r,x)) ∂N.datum.framed.leaf r := by
  have h₀ : (0:ℝ) ∈ Icc 0 N.S := ⟨le_rfl,N.length.1.le⟩
  refine (N.datum.R.S.integral_product hG).trans
    (setLIntegral_congr_fun measurableSet_Icc fun r hr => ?_)
  have hX : Measurable fun z : N.datum.R.S.Leaf N.datum.R.S.zero => N.datum.R.S.X (r,z) :=
    (N.datum.R.S.home.continuous.comp
      (Continuous.prodMk_right (⟨r,hr⟩ : N.datum.R.S.J))).measurable
  have h := (N.datum.R.S.framed_leaf N.datum.R.label N.datum.R.S.zero).lintegral_comp
    ((hG.comp hX).mul (N.lapse_measurable.comp hX))
  have hl : N.datum.framed.leaf r = N.datum.framed.leaf 0 := by
    rw [N.datum.framed.leaf_volume hr,N.datum.framed.leaf_volume h₀,N.volume_eq hr h₀]
  refine h.symm.trans (Eq.trans (lintegral_congr fun x => ?_)
    (congrArg (fun ν => ∫⁻ x, G (N.product (r,x)) * ENNReal.ofReal (N.datum.framed.n (r,x)) ∂ν)
      hl.symm))
  rw [N.datum.R.S.labels_zero]
  rfl

section Faces

variable (γ : FixedIndex N.datum.R.S) (θ : Sphere) (v : ℝ)

/-- The own-face measure `dt dA_t` of the face with the sign and the birth γ, the angle θ and the
level v. -/
def ownMeasure : Measure N.datum.R.S.M :=
  (N.datum.R.family.faceMeasure γ θ v).withDensity fun q => (ENNReal.ofReal (N.datum.R.S.n q))⁻¹

/-- The face energy uses `n dt dA_t` and the own-face coefficients use `dt dA_t`. -/
theorem lintegral_face {G : N.datum.R.S.M → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ q, G q ∂N.datum.R.family.faceMeasure γ θ v = ∫⁻ r in Icc γ.2.val N.S,
      ∫⁻ q, G q * ENNReal.ofReal (N.datum.R.S.n q) ∂N.datum.R.family.sectionArea γ θ r v ∧
    ∫⁻ q, G q ∂N.ownMeasure γ θ v = ∫⁻ r in Icc γ.2.val N.S,
      ∫⁻ q, G q ∂N.datum.R.family.sectionArea γ θ r v := by
  refine ⟨N.datum.R.family.lintegral_faceMeasure θ γ v hG,?_⟩
  have hm : Measurable fun q => (ENNReal.ofReal (N.datum.R.S.n q))⁻¹ := N.lapse_measurable.inv
  refine (lintegral_withDensity_eq_lintegral_mul _ hm hG).trans ?_
  refine (N.datum.R.family.lintegral_faceMeasure θ γ v (hm.mul hG)).trans ?_
  refine lintegral_congr fun r => lintegral_congr fun q => ?_
  have hn : ENNReal.ofReal (N.datum.R.S.n q) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (N.datum.R.S.n_pos q)).ne'
  change (ENNReal.ofReal (N.datum.R.S.n q))⁻¹ * G q * ENNReal.ofReal (N.datum.R.S.n q) = G q
  rw [mul_right_comm,ENNReal.inv_mul_cancel hn ENNReal.ofReal_ne_top,one_mul]

end Faces

end Curvature.NormalRecord.Record
