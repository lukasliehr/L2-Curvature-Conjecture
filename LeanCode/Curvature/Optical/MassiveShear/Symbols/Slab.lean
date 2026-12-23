import Curvature.Optical.MassiveShear.Symbols.Dyadic

/-!
# Arrays on the closed slab

For `st:fd116-1:coefficients`. A symbol is an array in time, position and angle which is smooth up
to the caps and has a given order uniformly in time. Sums, products, smooth functions, spatial and
angular derivatives of symbols are symbols by the calculus of orders.
-/

open Set Filter
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Optical.MassiveShear

open Angular (Space)
open Sharp (X)

/-- A time interval and the angles of a window. -/
structure Box extends Window where
  S : ℝ
  pos : 0 < S

namespace Box

variable (B : Box)

/-- The times, positions and angles of the box. -/
def dom : Set (ℝ × Space × X) := Icc 0 B.S ×ˢ univ ×ˢ B.W

theorem times_unique : UniqueDiffOn ℝ (Icc 0 B.S) := uniqueDiffOn_Icc B.pos

theorem mem_dom {t : ℝ} (ht : t ∈ Icc 0 B.S) (x : Space) {θ : X} (hθ : θ ∈ B.W) :
    (t,x,θ) ∈ B.dom := ⟨ht,mem_univ _,hθ⟩

end Box

/-- The spatial differential of an array at fixed time and angle. -/
def sx {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (u : ℝ × Space × X → F)
    (z : ℝ × Space × X) : Space →L[ℝ] F :=
  (fderiv ℝ (fun q => u (z.1,q)) z.2).comp (.inl ℝ Space X)

/-- The angular differential of an array at fixed time and position. -/
def sθ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (u : ℝ × Space × X → F)
    (z : ℝ × Space × X) : X →L[ℝ] F :=
  (fderiv ℝ (fun q => u (z.1,q)) z.2).comp (.inr ℝ Space X)

variable {F G H : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G]
    [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H] {B : Box} {s s' : ℝ}

/-- An array which is smooth up to the caps and of order `s` uniformly in time. -/
structure Symbol (B : Box) (s : ℝ) (u : ℝ × Space × X → F) : Prop where
  smooth : ContDiffOn ℝ ∞ u B.dom
  order : Order B.toWindow s fun (t : Icc 0 B.S) q => u (t,q)

namespace Symbol

variable {u u' : ℝ × Space × X → F} {v : ℝ × Space × X → G}

theorem at_time (h : ContDiffOn ℝ ∞ u B.dom) {t : ℝ} (ht : t ∈ Icc 0 B.S) (x : Space) {θ : X}
    (hθ : θ ∈ B.W) : ContDiffAt ℝ ∞ (fun q => u (t,q)) (x,θ) :=
  (h.comp (contDiffOn_const.prodMk contDiffOn_id) fun q (hq : q ∈ univ ×ˢ B.W) =>
    ⟨ht,hq⟩).contDiffAt ((isOpen_univ.prod B.isOpen).mem_nhds ⟨mem_univ _,hθ⟩)

theorem congr (h : Symbol B s u) (he : ∀ z ∈ B.dom, u' z = u z) : Symbol B s u' :=
  ⟨h.smooth.congr he,h.order.congr fun t x _ hθ => he _ (B.mem_dom t.2 x hθ)⟩

theorem mono (h : Symbol B s u) (hs : s' ≤ s) : Symbol B s' u := ⟨h.smooth,h.order.mono hs⟩

theorem cast (h : Symbol B s u) (hs : s' = s) : Symbol B s' u := hs ▸ h

theorem post (L : F →L[ℝ] G) (h : Symbol B s u) : Symbol B s fun z => L (u z) :=
  ⟨L.contDiff.comp_contDiffOn h.smooth,h.order.post L⟩

theorem bilinear (Q : F →L[ℝ] G →L[ℝ] H) (hu : Symbol B s u) (hv : Symbol B s' v) :
    Symbol B (s+s') fun z => Q (u z) (v z) :=
  ⟨(Q.contDiff.comp_contDiffOn hu.smooth).clm_apply hv.smooth,hu.order.bilinear Q hv.order⟩

theorem add (hu : Symbol B s u) (hv : Symbol B s u') : Symbol B s fun z => u z + u' z :=
  ⟨hu.smooth.add hv.smooth,hu.order.add hv.order⟩

theorem neg (hu : Symbol B s u) : Symbol B s fun z => -u z := ⟨hu.smooth.neg,hu.order.neg⟩

theorem sub (hu : Symbol B s u) (hv : Symbol B s u') : Symbol B s fun z => u z - u' z :=
  ⟨hu.smooth.sub hv.smooth,hu.order.sub hv.order⟩

theorem const_smul (c : ℝ) (hu : Symbol B s u) : Symbol B s fun z => c • u z :=
  ⟨contDiffOn_const.smul hu.smooth,hu.order.const_smul c⟩

theorem zero : Symbol B s fun _ => (0 : F) := ⟨contDiffOn_const,Order.zero⟩

theorem sum {κ : Type*} (t : Finset κ) {f : κ → ℝ × Space × X → F}
    (hf : ∀ i ∈ t, Symbol B s (f i)) : Symbol B s fun z => ∑ i ∈ t, f i z :=
  ⟨ContDiffOn.sum fun i hi => (hf i hi).smooth,Order.sum t fun i hi => (hf i hi).order⟩

theorem prodMk (hu : Symbol B s u) (hv : Symbol B s v) : Symbol B s fun z => (u z,v z) :=
  ⟨hu.smooth.prodMk hv.smooth,hu.order.prodMk hv.order⟩

/-- A smooth function of the angle. -/
theorem angle {f : X → F} (hf : ContDiffOn ℝ ∞ f B.W) : Symbol B 0 fun z => f z.2.2 :=
  ⟨hf.comp (contDiff_snd.comp contDiff_snd).contDiffOn fun _ hz => hz.2.2,Order.angle hf⟩

theorem constant (c : F) : Symbol B 0 fun _ => c := ⟨contDiffOn_const,Order.constant c⟩

theorem position : Symbol B (-1) fun z => z.2.1 :=
  ⟨(contDiff_fst.comp contDiff_snd).contDiffOn,Order.position⟩

/-- The time as an array. -/
theorem time : Symbol B 0 fun z => z.1 := by
  refine ⟨contDiffOn_fst,⟨fun _ _ _ _ => contDiffAt_const,fun m => ?_⟩⟩
  obtain ⟨C,h₀,hC⟩ := (Order.constant (ι := Icc 0 B.S) (Ω := B.toWindow) (1:ℝ)).const m
  refine ⟨B.S * C,fun t x θ hθ => ?_⟩
  let L : ℝ →L[ℝ] ℝ := (t:ℝ) • ContinuousLinearMap.id ℝ ℝ
  have hL : ‖L‖ ≤ B.S := by
    refine (norm_smul_le (t:ℝ) (ContinuousLinearMap.id ℝ ℝ)).trans ?_
    rw [ContinuousLinearMap.norm_id,mul_one,Real.norm_of_nonneg t.2.1]
    exact t.2.2
  have he : (fun _ : Space × X => (t:ℝ)) ∘ zoom x = fun q => L (((fun _ => 1) ∘ zoom x) q) :=
    funext fun _ => (mul_one (t:ℝ)).symm
  rw [he,mul_assoc]
  exact (jet_post L contDiffAt_const m).trans (mul_le_mul hL (hC t x θ hθ) JetProducts.nonneg
    B.pos.le)

/-- A smooth function of a symbol of order zero with values in a compact set. -/
theorem comp {f : F → G} {O C : Set F} (hO : IsOpen O) (hc : IsCompact C) (hs : C ⊆ O)
    (hf : ContDiffOn ℝ ∞ f O) (hu : Symbol B 0 u) (hm : ∀ z ∈ B.dom, u z ∈ C) :
    Symbol B 0 fun z => f (u z) :=
  ⟨hf.comp hu.smooth fun z hz => hs (hm z hz),
    hu.order.comp hO hc hs hf fun t x _ hθ => hm _ (B.mem_dom t.2 x hθ)⟩

/-- A smooth function of two symbols of order zero whose difference has order `s`. -/
theorem comp_sub {f : F → G} {O C : Set F} (hO : IsOpen O) (hc : IsCompact C) (hs : C ⊆ O)
    (hf : ContDiffOn ℝ ∞ f O) (hu : Symbol B 0 u) (hu' : Symbol B 0 u') (hm : ∀ z ∈ B.dom, u z ∈ C)
    (hm' : ∀ z ∈ B.dom, u' z ∈ C) (hd : Symbol B s fun z => u z - u' z) :
    Symbol B s fun z => f (u z) - f (u' z) :=
  ⟨(hf.comp hu.smooth fun z hz => hs (hm z hz)).sub (hf.comp hu'.smooth fun z hz => hs (hm' z hz)),
    hu.order.comp_sub hO hc hs hf hu'.order (fun t x _ hθ => hm _ (B.mem_dom t.2 x hθ))
      (fun t x _ hθ => hm' _ (B.mem_dom t.2 x hθ)) hd.order⟩

theorem clm_comp {a : ℝ × Space × X → F →L[ℝ] G} {b : ℝ × Space × X → H →L[ℝ] F}
    (ha : Symbol B s a) (hb : Symbol B s' b) : Symbol B (s+s') fun z => (a z).comp (b z) :=
  ⟨ha.smooth.clm_comp hb.smooth,ha.order.clm_comp hb.order⟩

theorem clm_apply {a : ℝ × Space × X → F →L[ℝ] G} {b : ℝ × Space × X → F}
    (ha : Symbol B s a) (hb : Symbol B s' b) : Symbol B (s+s') fun z => a z (b z) :=
  ⟨ha.smooth.clm_apply hb.smooth,ha.order.clm_apply hb.order⟩

theorem smul {a : ℝ × Space × X → ℝ} (ha : Symbol B s a) (hu : Symbol B s' u) :
    Symbol B (s+s') fun z => a z • u z :=
  ha.bilinear (ContinuousLinearMap.lsmul ℝ ℝ) hu

theorem mul {a b : ℝ × Space × X → ℝ} (ha : Symbol B s a) (hb : Symbol B s' b) :
    Symbol B (s+s') fun z => a z * b z := ha.smul hb

/-- An array whose difference from an array of order zero has positive order. -/
theorem of_sub (h : Symbol B s fun z => u z - u' z) (hs : 0 ≤ s) (hu : Symbol B 0 u') :
    Symbol B 0 u := ((h.mono hs).add hu).congr fun _ _ => (sub_add_cancel _ _).symm

private theorem smooth_partial (hu : ContDiffOn ℝ ∞ u B.dom) :
    ContDiffOn ℝ ∞ (fun z : ℝ × Space × X => fderiv ℝ (fun q => u (z.1,q)) z.2) B.dom :=
  partial_smooth B.times_unique (isOpen_univ.prod B.isOpen) hu

/-- A spatial derivative raises the order by one. -/
theorem dx (hu : Symbol B s u) : Symbol B (s+1) (sx u) :=
  ⟨(smooth_partial hu.smooth).clm_comp contDiffOn_const,hu.order.dx⟩

/-- An angular derivative at a fixed position preserves the order. -/
theorem dθ (hu : Symbol B s u) : Symbol B s (sθ u) :=
  ⟨(smooth_partial hu.smooth).clm_comp contDiffOn_const,hu.order.dθ⟩

/-- Pointwise values. -/
theorem value (h : Symbol B s u) : ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc 0 B.S, ∀ x, ∀ θ ∈ B.K,
    ‖u (t,x,θ)‖ ≤ C * weight x ^ (-s) := by
  obtain ⟨C,h₀,hC⟩ := h.order.value
  exact ⟨C,h₀,fun t ht x θ hθ => hC ⟨t,ht⟩ x θ hθ⟩

/-- The derivative in the position at a fixed time and angle. -/
theorem hasFDerivAt_position (hu : ContDiffOn ℝ ∞ u B.dom) {t : ℝ} (ht : t ∈ Icc 0 B.S) (x : Space)
    {θ : X} (hθ : θ ∈ B.W) : HasFDerivAt (fun y => u (t,y,θ)) (sx u (t,x,θ)) x :=
  HasFDerivAt.comp (g := fun q => u (t,q)) (f := fun y => (y,θ)) x
    ((at_time hu ht x hθ).differentiableAt (by simp)).hasFDerivAt (hasFDerivAt_prodMk_left x θ)

/-- The derivative in the angle at a fixed time and position. -/
theorem hasFDerivAt_angle (hu : ContDiffOn ℝ ∞ u B.dom) {t : ℝ} (ht : t ∈ Icc 0 B.S) (x : Space)
    {θ : X} (hθ : θ ∈ B.W) : HasFDerivAt (fun ϑ => u (t,x,ϑ)) (sθ u (t,x,θ)) θ :=
  HasFDerivAt.comp (g := fun q => u (t,q)) (f := fun ϑ => (x,ϑ)) θ
    ((at_time hu ht x hθ).differentiableAt (by simp)).hasFDerivAt (hasFDerivAt_prodMk_right x θ)

end Symbol
end Curvature.Optical.MassiveShear
