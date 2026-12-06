// Apply the saved theme before first paint (avoids a light/dark flash).
(function () {
  try {
    var t = localStorage.getItem("tlaviz.theme") || "light";
    document.documentElement.setAttribute("data-theme", t);
  } catch (e) { /* storage unavailable */ }
})();
